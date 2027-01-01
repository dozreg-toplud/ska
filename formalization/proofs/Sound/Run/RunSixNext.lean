import proofs.Sound.Run.RunSix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for `[%6 p q r]` toward a goal with a need: the path without lazy needs

The case `[%6 p q r]` of `$` of `+run` under `[%next laz then]` where every entry of `laz` asks for nothing
(`+none-equivalent`), on the compiler of the lax join: the model `sixNextSimpleCS` at `mono` `|` and
`sixNextSimpleC` at `mono` `&`.  `+fork-sure` gives the sure part of `laz` two copies at the blocks `o-0` and
`o-1`, which join at `barg`; the branches run toward the copies in the region `[id region]`; `+sect` makes the
blocks `yes` and `nuh` and the need of the fork (`sideNeed` of `RunSix.lean`); the test runs toward
`[%pick yes nuh]`; `+copy`.

1. `sect_plain`: `+sect` where every proxy the branches made has the id of their region in its tag: it threads
   nothing, and the state after it is `sixMid` of `RunSix.lean`.
2. `runSoft_join`, `RunS_join`: the law of `+fork-sure` for `RunS`.  The run from the block of a copy under the
   request of the copy in a form `f0` is the run from the target of the need under the requests of the need in a
   form `f`, the one that the store shows after the pass (`join_entry` of `RunJoin.lean`), whatever soft calls
   are open, for a need with no entry at a soft label.
3. `StOK_grow`, `Forked`, `ForkSteps.eval`: the state after `+fork-sure`.
4. `SixNSteps`, `sixN_steps`, `sixN_steps_H`: the steps of the model, read once for each `mono`.
5. `six_next_main`: `PostN` and `RunEqNA` of the `%6` from (RUN) for `p` (toward `%pick`), `q` and `r` (toward a
   goal with a need), by `six_tail` of `RunSix.lean`, whatever soft calls are open, for a goal whose need has no
   entry at a soft label.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. `+sect` where no proxy leaves the region of the branches -/

theorem get_foldl_del {ν : Type} (k : Nat) : ∀ (l : List Nat) (a : TM ν) (e : ν),
    HoonMap.get (l.foldl HoonMap.del a) k = some e → HoonMap.get a k = some e ∧ k ∉ l
  | [], _, _, h => ⟨h, by simp⟩
  | x :: l, a, e, h => by
    obtain ⟨h1, h2⟩ := get_foldl_del k l (HoonMap.del a x) e h
    rw [HoonMap.get_del] at h1
    split at h1
    · cases h1
    · rename_i hne
      exact ⟨h1, by simp [hne, h2]⟩

/-- `~(dif by a) b`: an entry of `a` whose key is not in `b`. -/
theorem get_difM {ν : Type} (a b : TM ν) (k : Nat) (e : ν) (h : HoonMap.get (difM a b) k = some e) :
    HoonMap.get a k = some e ∧ HoonMap.get b k = none := by
  obtain ⟨h1, h2⟩ := get_foldl_del k _ a e h
  refine ⟨h1, ?_⟩
  cases eb : HoonMap.get b k with
  | none => rfl
  | some v => exact absurd ((HoonMapKeys.mem_keys b k).2 (by rw [eb]; rfl)) h2

/-- A `rep` of `+sect` over proxies that are all inside the region of the branches changes nothing. -/
theorem sectFold_id (rid : Nat) (yes : Bool) (made : TM (Nat × List Nat))
    (hm : ∀ k e, HoonMap.get made k = some e → rid ∈ e.2) :
    ∀ (l : List Nat) (acc : SectAcc TM) (g : Gen TM), l.foldlM (sectStep rid yes made) acc g = some (acc, g)
  | [], _, _ => rfl
  | k :: l, acc, g => by
    have e : sectStep rid yes made acc k g = some (acc, g) := by
      unfold sectStep
      cases em : HoonMap.get made k with
      | none => rfl
      | some e =>
        obtain ⟨df, tag⟩ := e
        have hin : tag.any (· == rid) = true := List.any_eq_true.2 ⟨rid, hm k _ em, by simp⟩
        simp only [hin, ite_true]
    rw [List.foldlM_cons]
    show (sectStep rid yes made acc k g).bind (fun p => l.foldlM (sectStep rid yes made) p.1 p.2) = _
    rw [e]
    exact sectFold_id rid yes made hm l acc g

theorem lensHop_same (b : Blob) (t : Jmp) (h : b.fin = Termin.hop t) : lensHop t.args b = some b := by
  cases b with
  | mk par body fin => simp only at h; subst h; rfl

/-- `~(jab by blocks)` with a gate that gives the block back. -/
theorem jab_same {o : Nat} {f : Blob → Option Blob} {g : Gen TM} {r : Unit × Gen TM}
    (h : jabBlock o f g = some r) {b : Blob} (hb : HoonMap.get g.blocks o = some b) (hf : f b = some b) :
    r = ((), g) := by
  unfold jabBlock at h
  rw [hb] at h
  simp only [Option.bind_some, hf, Option.map_some, put_same _ _ _ hb, Option.some.injEq] at h
  exact h.symm

/-- **The threading of `+sect` where every proxy the branches made is inside their region**: nothing changes. -/
theorem sectThread_plain (rid o0e o1e : Nat) (cB cW : TM (Nat × List Nat)) (g g' : Gen TM)
    (h : sectThread rid o0e o1e cB cW g = some ((), g'))
    (h0 : ∀ k e, HoonMap.get g.cond k = some e → HoonMap.get cW k = none → rid ∈ e.2)
    (h1 : ∀ k e, HoonMap.get cW k = some e → HoonMap.get cB k = none → rid ∈ e.2) : g' = g := by
  have m0 : ∀ k e, HoonMap.get (difM g.cond cW) k = some e → rid ∈ e.2 := fun k e hk =>
    h0 k e (get_difM _ _ k e hk).1 (get_difM _ _ k e hk).2
  have m1 : ∀ k e, HoonMap.get (difM cW cB) k = some e → rid ∈ e.2 := fun k e hk =>
    h1 k e (get_difM _ _ k e hk).1 (get_difM _ _ k e hk).2
  unfold sectThread at h
  cases e0 : HoonMap.get g.blocks o0e with
  | none => rw [e0] at h; cases h
  | some b0 =>
    cases e1 : HoonMap.get g.blocks o1e with
    | none => rw [e0, e1] at h; cases h
    | some b1 =>
      rw [e0, e1] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i t0 t1 f0 f1
        by_cases ht : t0.there ≠ t1.there
        · rw [ite_eq_left ht] at h; cases h
        rw [ite_eq_right ht] at h
        cases ebt : HoonMap.get g.blocks t0.there with
        | none => rw [ebt] at h; cases h
        | some bt =>
          rw [ebt] at h
          simp only [Option.bind_some] at h
          obtain ⟨acc1, g1, a1, h⟩ := bindC_some h
          rw [sectFold_id rid true _ m0] at a1
          cases a1
          obtain ⟨acc2, g2, a2, h⟩ := bindC_some h
          rw [sectFold_id rid false _ m1] at a2
          cases a2
          obtain ⟨u1, g3, j1, h⟩ := bindC_some h
          cases jab_same j1 ebt rfl
          obtain ⟨u2, g4, j2, h⟩ := bindC_some h
          cases jab_same j2 e0 (lensHop_same b0 t0 f0)
          cases jab_same h e1 (lensHop_same b1 t1 f1)
          rfl
      · cases h

/-- **`+sect` where every proxy the branches made is inside their region** (the tag of each holds the id of the
region): the blocks `yes` and `nuh`, tagged, and nothing else; the state is `sixMid`. -/
theorem sect_plain (nex0 nex1 : NextL LS) (o0e o1e rid : Nat) (region : List Nat) (cB cW : TM (Nat × List Nat))
    (s s' : GenSf TM) (res : Lazy LS × Nat × Nat)
    (h : liftS (sect nex0 nex1 o0e o1e (rid :: region) cB cW) s = some (res, s')) (hd : s.g.drop = false)
    (h0 : ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get cW k = none → rid ∈ e.2)
    (h1 : ∀ k e, HoonMap.get cW k = some e → HoonMap.get cB k = none → rid ∈ e.2) :
    nex0.th.args = [] ∧ nex1.th.args = [] ∧
    res = (sideNeed s.g.bo (s.g.bo + 1) nex0.laz nex1.laz, s.g.bo, s.g.bo + 1) ∧
    s' = sixMid s nex0.th nex1.th (rid :: region) := by
  simp only [sect] at h
  rw [liftS_bind] at h
  obtain ⟨o0b, sa, e1, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨o1b, sb, e2, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨u3, sc, e3, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨u4, sd, e4, h⟩ := bind_some h
  obtain ⟨rfl, rfl, rfl⟩ := MidSteps.eval ⟨sa, sb, sc, e1, e2, e3, e4⟩ hd
  rw [liftS_bind] at h
  obtain ⟨gg, se, e5, h⟩ := bind_some h
  have e5' : some ((sixMid s nex0.th nex1.th (rid :: region)).g, sixMid s nex0.th nex1.th (rid :: region)) =
      some (gg, se) := e5
  cases e5'
  rw [ite_eq_right (by rw [show (sixMid s nex0.th nex1.th (rid :: region)).g.drop = s.g.drop from rfl, hd]; simp)] at h
  rw [liftS_bind] at h
  obtain ⟨u6, sf, e6, h⟩ := bind_some h
  obtain ⟨gf, e6', rfl⟩ := liftS_some e6
  have hgf := sectThread_plain rid o0e o1e cB cW _ gf e6' h0 h1
  subst hgf
  by_cases ha0 : nex0.th.args ≠ []
  · rw [ite_eq_left ha0] at h; simp [liftS] at h
  rw [ite_eq_right ha0] at h
  by_cases ha1 : nex1.th.args ≠ []
  · rw [ite_eq_left ha1] at h; simp [liftS] at h
  rw [ite_eq_right ha1] at h
  have h' : some ((sideNeed s.g.bo (s.g.bo + 1) nex0.laz nex1.laz, s.g.bo, s.g.bo + 1),
      sixMid s nex0.th nex1.th (rid :: region)) = some (res, s') := h
  cases h'
  exact ⟨Classical.not_not.1 ha0, Classical.not_not.1 ha1, rfl, rfl⟩

/-! ## 2. The law of `+fork-sure` for `RunS` -/

/-- A block `[~ ~ %hop j]` where the hook does nothing: its requests, then the jump. -/
theorem runSoft_hop_block {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} (o : Nat)
    (j : Jmp) (ho : HoonMap.get bl o = some ⟨[], [], Termin.hop j⟩) (hX : X.Inert o) (st : σ) (m : Regs)
    (tr : Trace) :
    runSoft O bl X rq scry st m tr ⟨[], o⟩ =
      match fills m (rq.filter (·.o == o)) with
      | none => some (Tone.two tr, st)
      | some m1 => runSoft O bl X rq scry st m1 tr j := by
  rw [runSoft_eq]
  show (HoonMap.get bl o).bind _ = _
  rw [ho]
  simp only [Option.bind_some]
  rw [stepX_inert (j := ⟨[], o⟩) hX, blockStep_nopar O scry _ rfl]
  unfold blockRest fills
  cases List.foldlM fillReq m (rq.filter (·.o == o)) with
  | none => rfl
  | some m1 =>
    show ((runOps O scry st m1 tr []).bind _).bind _ = _
    rw [runOps_nil]; rfl

/-- A block `[par ~ %hop j]` with no request at it where the hook does nothing: the pass, then the jump. -/
theorem runSoft_join_block {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} (b : Nat)
    (par : List Nat) (j : Jmp) (args : List (Option Nat)) (hb : HoonMap.get bl b = some ⟨par, [], Termin.hop j⟩)
    (hX : X.Inert b) (hrq : rq.filter (·.o == b) = []) (st : σ) (m : Regs) (tr : Trace) :
    runSoft O bl X rq scry st m tr ⟨args, b⟩ =
      (evalPass args par m).bind fun m2 => runSoft O bl X rq scry st m2 tr j := by
  rw [runSoft_eq]
  show (HoonMap.get bl b).bind _ = _
  rw [hb]
  simp only [Option.bind_some]
  rw [stepX_inert (j := ⟨args, b⟩) hX]
  unfold blockStep
  rw [hrq]
  cases evalPass args par m with
  | none => rfl
  | some m1 =>
    show ((runOps O scry st m1 tr []).bind _).bind _ = _
    rw [runOps_nil]; rfl

/-- A block without parameters where the hook does nothing, whose requests cannot be honoured: a crash with the
trace. -/
theorem runSoft_entry_crash {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {t : Nat}
    {bt : Blob} (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = []) (hX : X.Inert t) (st : σ) (m : Regs)
    (tr : Trace) (hf : fills m (rq.filter (·.o == t)) = none) :
    runSoft O bl X rq scry st m tr ⟨[], t⟩ = some (Tone.two tr, st) := by
  rw [runSoft_eq]
  show (HoonMap.get bl t).bind _ = _
  rw [hbt]
  simp only [Option.bind_some]
  rw [stepX_inert (j := ⟨[], t⟩) hX, blockStep_nopar O scry _ hpar]
  unfold blockRest
  unfold fills at hf
  rw [hf]; rfl

/-- **The run from a new block that jumps to a new join, which hops to `t`, is the run from `t`, for `runSoft`**: the hooks do nothing at the block of the copy, at the
join and at the target, and are `HookOK` on the closed set `C`. -/
theorem runSoft_join {N : Nat} (C : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    {rq rq' : List Req} (o0 barg t : Nat) (n0 ned : Need) (bt : Blob)
    (ho0 : HoonMap.get bl' o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, barg⟩⟩)
    (hbarg : HoonMap.get bl' barg = some ⟨flattenNeed ned, [], Termin.hop ⟨[], t⟩⟩)
    (hXo : X'.Inert o0) (hXb : X'.Inert barg)
    (hrqb : rq'.filter (·.o == barg) = [])
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = []) (hbt' : HoonMap.get bl' t = some bt)
    (hrt : RegsBelow N bt) (hXt : X.Inert t ∧ X'.Inert t) (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = HoonMap.get bl x)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hrq : ∀ x, C x → ∀ a a', Agree N a a' →
      FRel N (fills a (rq.filter (·.o == x))) (fills a' (rq'.filter (·.o == x))))
    (hXC : ∀ x, C x → HookOK N (fun _ => True) C (fun _ => []) X X' x)
    (st : σ) (m : Regs) (tr : Trace)
    (h : (fills m (rq'.filter (·.o == o0)) = none ∧ fills m (rq.filter (·.o == t)) = none) ∨
      ∃ m1 m2, fills m (rq'.filter (·.o == o0)) = some m1 ∧
        evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1 = some m2 ∧
        FRel N (fills m (rq.filter (·.o == t))) (fills m2 (rq'.filter (·.o == t)))) :
    runSoft O bl' X' rq' scry st m tr ⟨[], o0⟩ = runSoft O bl X rq scry st m tr ⟨[], t⟩ := by
  rw [runSoft_hop_block o0 _ ho0 hXo]
  rcases h with ⟨h1, h2⟩ | ⟨m1, m2, h1, h2, h3⟩
  · rw [h1, runSoft_entry_crash hbt hpar hXt.1 st m tr h2]
  · rw [h1]
    show runSoft O bl' X' rq' scry st m1 tr ⟨(flattenNeed n0).map some, barg⟩ = _
    rw [runSoft_join_block barg _ _ _ hbarg hXb hrqb, h2]
    show runSoft O bl' X' rq' scry st m2 tr ⟨[], t⟩ = _
    symm
    refine runSoft_tail_prep (Stable.true N) C (fun _ => []) t (fun _ _ => rfl) bt hbt hpar (by rw [hbt']; rfl) hrt hXt hsucc
      (fun x hx => by rw [hbl x hx]; cases HoonMap.get bl x <;> rfl) hreg ?_ hXC st m m2 tr
      (entryRel_nil O scry st tr _ m2 _ h3)
    intro x hx st' tr' a a' hA _
    exact entryRel_nil O scry st' tr' _ a' _ (hrq x hx a a' hA)

/-- **The run from the block of a copy is the run from the target of the need**, for a need whose entries ask
for nothing and are at no soft label.  The state `s'` has the open code, the soft calls, the soft labels and the
proxies of `s` below the counters of `s`, the block `o0` that hops with the registers of the copy `sur0` to the
join `barg`, and the join, whose parameters are the registers of the sure part of `laz` and which hops to the
target of `laz`; neither is the block of a bond.  For the form `f0` of the copy's request there is a form `f` of
the need's requests such that the run of `s'` from `o0` under the request of the copy and the riders is the run
of `s` from the target under the requests of `laz` and the riders; other frames `E` at blocks made since `s`,
whose soft labels name calls opened since `s`, change nothing. -/
theorem RunS_join {s s' : GenSf TM} (hok : StOK s) (hok' : StOK s')
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsoft : ∀ o, o < s.g.bo → HoonMap.get s'.soft o = HoonMap.get s.soft o)
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hsofp : ∀ l, l < s.g.bo → HoonMap.get s'.sofp l = HoonMap.get s.sofp l)
    (o0 barg : Nat) (sur0 : Sure LS) (laz : Lazy LS) (th : Jmp) (hlok : sur0.lok = laz.sure.lok)
    (ho0 : HoonMap.get (unpM s'.g) o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, barg⟩⟩)
    (hbarg : HoonMap.get (unpM s'.g) barg = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩)
    (hso0 : HoonMap.get s'.soft o0 = none) (hsob : HoonMap.get s'.soft barg = none)
    (hlo : s.g.bo ≤ o0) (hlb : s.g.bo ≤ barg) (hne : o0 ≠ barg)
    (hs : Shape sur0.ned laz.sure.ned) (hnd0 : (flattenNeed sur0.ned).Nodup)
    (h0 : ∀ x ∈ flattenNeed sur0.ned, s.g.re ≤ x)
    (hG : GoalN s laz th) (hns : NoSoftEnt s laz)
    (hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true)
    (w : World σ) (E : List Req) (hE : ∀ q ∈ E, s.g.bo ≤ q.o ∧ q.o ≠ o0 ∧ q.o ≠ barg)
    (hEl : ∀ q ∈ E, ∀ p, HoonMap.get s'.sofp q.o = some p → s.g.bo ≤ p.o)
    (v : Noun) (f0 : Form) (rs : List Rider)
    (hWf : ∀ q ∈ w.frames, q.o < s.g.bo) (hWr : ∀ q ∈ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hN : NeedsOK s (rs.map (·.1)))
    (hRA : RidersApart ((laz, A 0, whole) :: rs)) :
    ∃ f, RunS (gul := gul) { w with frames := E ++ w.frames } s' (jmp0 o0) (about v o0 (ofSure sur0) f0 ++ riders o0 rs) =
      RunS (gul := gul) w s th (about v th.there laz f ++ riders th.there rs) := by
  obtain ⟨n0, lok0⟩ := sur0
  simp only at hlok
  subst hlok
  cases th with
  | mk targs tt =>
  have hta : targs = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have htlt : tt < s.g.bo := htl.1
  have htso : HoonMap.get s.soft tt = none := hG.th_soft
  have htno : HoonMap.get s.sofp tt = none := hok.not_label (by rw [hbt]; rfl)
  obtain ⟨hRh, hRt⟩ := List.pairwise_cons.1 hRA
  have hEr := hN.ridersE_lt hok
  have hned : ∀ x ∈ flattenNeed laz.sure.ned, x < s.g.re := fun x hx => hG.regs x (mem_lazyRegs.2 (Or.inl hx))
  have hnd : (flattenNeed laz.sure.ned).Nodup := by
    have := hG.nodup
    rw [lazyRegs_eq] at this
    exact (List.nodup_append.1 this).1
  -- the entries of the need ask for nothing
  have hnoop : ∀ (f : Form), ∀ q ∈ entries v laz f, ∀ m, fillReq m q = some m := fun f q hq m =>
    noneEq_noop v f 0 (⟨Sure.bunt, laz.ents⟩ : Lazy LS) hnone q (List.mem_cons_of_mem _ hq) m
  have eNo : ∀ (f : Form) (x : Nat) (rest : List Req) (a : Regs),
      fills a ((entries v laz f).filter (·.o == x) ++ rest) = fills a rest := fun f x rest a =>
    fills_noop _ _ a (fun q hq => hnoop f q (List.mem_filter.1 hq).1)
  -- the requests at each block
  have L0 : ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames)).filter
      (·.o == o0) = ⟨o0, ⟨n0, laz.sure.lok⟩, v, f0⟩ :: ridersS o0 rs := by
    have z1 : E.filter (·.o == o0) = [] := filter_o_nil (fun q hq => (hE q hq).2.1)
    have z2 : w.frames.filter (·.o == o0) = [] := filter_o_nil (fun q hq => by have := hWf q hq; omega)
    have z3 : (riders o0 rs).filter (·.o == o0) = ridersS o0 rs :=
      riders_at_self o0 rs (fun q hq => by have := hEr q hq; omega)
    rw [about_eq, entries_ofSure]
    simp [List.filter_append, z1, z2, z3, ofSure]
  have Lx : ∀ x, x < s.g.bo →
      ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames)).filter (·.o == x) =
        (ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    have hxo : x ≠ o0 := by omega
    have z1 : E.filter (·.o == x) = [] := filter_o_nil (fun q hq => by have := (hE q hq).1; omega)
    rw [about_eq, entries_ofSure, List.cons_append, List.cons_append,
      filter_cons_ne (Ne.symm hxo), List.nil_append, List.filter_append, List.filter_append,
      riders_at_other _ _ rs hxo, z1, List.nil_append]
  have Lb : ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames)).filter
      (·.o == barg) = [] := by
    have z1 : E.filter (·.o == barg) = [] := filter_o_nil (fun q hq => (hE q hq).2.2)
    have z2 : w.frames.filter (·.o == barg) = [] := filter_o_nil (fun q hq => by have := hWf q hq; omega)
    have z3 : (ridersE rs).filter (·.o == barg) = [] := filter_o_nil (fun q hq => by have := hEr q hq; omega)
    rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, filter_cons_ne hne,
      List.nil_append, List.filter_append, List.filter_append,
      riders_at_other _ _ rs (Ne.symm hne), z1, z2, z3]
    rfl
  have Rx : ∀ (f : Form) x, x ≠ tt → ((about v tt laz f ++ riders tt rs) ++ w.frames).filter (·.o == x) =
      (entries v laz f).filter (·.o == x) ++ ((ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro f x hx
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
      List.filter_append, riders_at_other _ _ rs hx, List.append_assoc]
  have Rt : ∀ (f : Form), ((about v tt laz f ++ riders tt rs) ++ w.frames).filter (·.o == tt) =
      ⟨tt, laz.sure, v, f⟩ :: ((entries v laz f).filter (·.o == tt) ++
        ((riders tt rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt))) := by
    intro f
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨tt, laz.sure, v, f⟩ : Req),
      List.filter_append, List.filter_append, List.append_assoc]
  -- at the target: the request of the need and the sure parts of the riders, then the entries and the rest
  have hkey : ∀ (f : Form), fills w.store (((about v tt laz f ++ riders tt rs) ++ w.frames).filter (·.o == tt)) =
      (fills w.store (⟨tt, laz.sure, v, f⟩ :: ridersS o0 rs)).bind
        (fun a => fills a ((entries v laz f).filter (·.o == tt) ++
          ((ridersE rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt)))) := by
    intro f
    rw [Rt, fills_cons, fills_cons, Option.bind_assoc]
    congr 1; funext m1
    have hap : ∀ q ∈ (entries v laz f).filter (·.o == tt), ∀ e ∈ ridersS o0 rs, ∀ r ∈ flattenNeed q.sur.ned,
        r ∉ flattenNeed e.sur.ned := by
      intro q hq e he r hr hr'
      simp only [ridersS, List.mem_map] at he
      obtain ⟨r', hr'm, rfl⟩ := he
      exact hRh r' hr'm r (entries_regs (List.mem_filter.1 hq).1 r hr) (mem_lazyRegs.2 (Or.inl hr'))
    have e1 : ∀ a, fills a ((riders tt rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt)) =
        fills a (ridersS o0 rs ++ ((ridersE rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt))) := by
      intro a
      rw [fills_append, ← fills_riders_at tt rs a hRt, fills_append, Option.bind_assoc, fills_ridersS tt o0 rs a,
        fills_append]
      congr 1; funext m2
      rw [fills_append]
    rw [fills_append]
    simp only [e1]
    rw [← fills_append, ← List.append_assoc, fills_append, fills_swap _ _ m1 hap, ← fills_append,
      List.append_assoc, fills_append]
  have hRS : ∀ q ∈ ridersS o0 rs, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ flattenNeed laz.sure.ned := by
    intro q hq x hx
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact ⟨hN.sure_lt r hr x hx, fun hx' =>
      hRh r hr x (mem_lazyRegs.2 (Or.inl hx')) (mem_lazyRegs.2 (Or.inl hx))⟩
  have hsucc : ∀ j ∈ Opt.getJmps bt.fin, j.there < s.g.bo ∧ rank j.there < rank tt := by
    intro j hj
    exact htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
  have hreg : ∀ x b, (x < s.g.bo ∧ rank x < rank tt) → HoonMap.get (unpM s.g) x = some b →
      RegsBelow s.g.re b ∧ ∀ j ∈ Opt.getJmps b.fin, j.there < s.g.bo ∧ rank j.there < rank tt := by
    intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  obtain ⟨f, hje⟩ := join_entry (N := s.g.re) hs laz.sure.lok v o0 tt f0 (ridersS o0 rs) w.store hnd0 hnd h0 hned
    hRS
  refine ⟨f, ?_⟩
  -- the requests at soft labels: those of the entries of the riders and those of the other frames
  have hlabR : labs s ((about v tt laz f ++ riders tt rs) ++ w.frames) =
      labs s (ridersE rs) ++ labs s w.frames := by
    rw [labs_append, labs_append, labs_riders htno rs,
      labs_nil_of (fun q hq => by
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact htno
        · exact hns.entries hq), List.nil_append]
  have hregL : ∀ q ∈ labs s ((about v tt laz f ++ riders tt rs) ++ w.frames),
      ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re := by
    intro q hq r hr
    rw [hlabR] at hq
    rcases List.mem_append.1 hq with hq | hq
    · have hq' := mem_labs hq
      simp only [ridersE, List.mem_flatMap] at hq'
      obtain ⟨rd, hrd, he⟩ := hq'
      obtain ⟨q', hq'', _, hs'⟩ := entries_o he
      exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r
        (mem_lazyRegs.2 (Or.inr ⟨q', hq'', by rw [hs']; exact hr⟩))
    · exact hWr q (mem_labs hq) r hr
  have hpend : ∀ x, x < s.g.bo →
      pend s' ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames)) x =
        pend s ((about v tt laz f ++ riders tt rs) ++ w.frames) x := by
    intro x hx
    have ho0n' : HoonMap.get s'.sofp o0 = none := hok'.not_label (by rw [ho0]; rfl)
    have hlabL : labs s' ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames)) =
        labs s' (ridersE rs) ++ (labs s' E ++ labs s' w.frames) := by
      rw [labs_append, labs_append, labs_append, labs_riders ho0n' rs,
        labs_nil_of (fun q hq => by
          rw [about_eq, entries_ofSure] at hq
          rw [List.mem_singleton.1 hq]; exact ho0n'), List.nil_append]
    have hEn : (labs s' E).filter (atBond s' x) = [] :=
      atBond_nil (fun q hq p hp => by have := hEl q (mem_labs hq) p hp; omega)
    rw [pend_labs, hlabL, pend_skip _ _ _ _ hEn, ← labs_append, ← pend_labs,
      pend_labs s, hlabR, ← labs_append, ← pend_labs]
    refine pend_congr (fun q hq => ?_) x
    rcases List.mem_append.1 hq with hq | hq
    · exact hsofp _ (hEr q hq)
    · exact hsofp _ (hWf q hq)
  rw [RunS_eq, RunS_eq]
  congr 1
  show runSoft w.O (unpM s'.g)
      (softX w.O gul s' ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames)))
      ((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) f0 ++ riders o0 rs) ++ (E ++ w.frames))
      gul w.st w.store w.trace ⟨[], o0⟩ =
    runSoft w.O (unpM s.g) (softX w.O gul s ((about v tt laz f ++ riders tt rs) ++ w.frames))
      ((about v tt laz f ++ riders tt rs) ++ w.frames) gul w.st w.store w.trace ⟨[], tt⟩
  refine runSoft_join (N := s.g.re) (fun x => x < s.g.bo ∧ rank x < rank tt) o0 barg tt n0 laz.sure.ned bt ho0
    hbarg (softX_inert hso0) (softX_inert hsob) Lb hbt hpar (by rw [hfr tt htlt]; exact hbt) (unpM_regs hok hbt)
    ⟨softX_inert htso, softX_inert (by rw [hsoft tt htlt]; exact htso)⟩ hsucc (fun x hx => hfr x hx.1) hreg
    ?hrq ?hXC w.st w.store w.trace ?h
  case hXC =>
    intro x hx
    exact hookOK_of (s := s) (s' := s') hok (Nat.le_refl _) (Stable.true _) _ (fun _ => []) w.O gul
      (fun y hy => hsoft y hy.1) hcond (fun _ _ _ _ => rfl) (fun y e hy _ => hpend y hy.1) hregL
      (fun y e hy he hk => ⟨hok.soft.out y e he hk, Nat.lt_trans (hrankS y e he hk) hy.2⟩) x hx
  case hrq =>
    intro x hx a a' hA
    have hxt : x ≠ tt := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
    rw [Lx x hx.1, Rx f x hxt, eNo]
    exact FRel.fills _ hA
  case h =>
    rw [L0, hkey f, Lx tt htlt]
    rcases hje with ⟨a, b⟩ | ⟨a1, m1, m2, ea, eb, ep, hA⟩
    · have a' : fills w.store (⟨tt, laz.sure, v, f⟩ :: ridersS o0 rs) = none := a
      exact Or.inl ⟨b, by rw [a']; rfl⟩
    · have ea' : fills w.store (⟨tt, laz.sure, v, f⟩ :: ridersS o0 rs) = some a1 := ea
      refine Or.inr ⟨m1, m2, eb, ep, ?_⟩
      rw [ea']
      show FRel s.g.re (fills a1 _) _
      rw [eNo]
      exact FRel.fills _ hA

/-! ## 3. The state after `+fork-sure` -/

/-- `StOK` of a state that has the blocks of `s` and new blocks at new labels, which jump to blocks of `s` or
down a rank `rk` among themselves, and the proxies of `s`. -/
theorem StOK_grow {s s' : GenSf TM} (h : StOK s) (hd : s'.g.drop = false) (hbo : s.g.bo ≤ s'.g.bo)
    (hre : s.g.re ≤ s'.g.re) (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    (rk : Nat → Nat)
    (hkeep : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → (HoonMap.get s'.g.blocks o).isSome = true)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b → HoonMap.get s.g.blocks o = some b ∨
      ((s.g.bo ≤ o ∧ o < s'.g.bo) ∧ (∀ t ∈ finTargets b.fin, t < s.g.bo ∨ (t < s'.g.bo ∧ rk t < rk o)) ∧
        (∀ x ∈ b.par ++ Opt.blockDefs b, x < s'.g.re) ∧
        ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s'.g.re))
    (htagl : ∀ x t, HoonMap.get s'.g.tags x = some t → x < s'.g.bo)
    (hnb : ∀ o b, HoonMap.get s'.g.blocks o = some b → s.g.bo ≤ o →
      ∀ t ∈ finTargets b.fin, HoonMap.get s.soft t = none)
    (htgo : ∀ x, x < s.g.bo → (HoonMap.get s'.g.tags x).isSome = true →
      (HoonMap.get s.g.tags x).isSome = true) : StOK s' := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, t < s.g.bo → rank t ≤ M :=
    ⟨_, fun t ht => le_sum_map rank (List.range s.g.bo) t (List.mem_range.2 ht)⟩
  refine ⟨hd, ?lab, ⟨fun x => if x < s.g.bo then rank x else M + 1 + rk x, ?acyc, ?acycS⟩, ?defs, ?cond, ?uses,
    fun l p hp => by rw [hso]; rw [hsp] at hp; exact h.sofp l p hp, htagl,
    h.dom.blocks hbo hso hsp (fun x b' hb' => by
      rcases hb x b' hb' with h1 | ⟨⟨h2, _⟩, _⟩
      · exact Or.inl ⟨b', h1, rfl, htgo x (h.lab x b' h1).1⟩
      · exact Or.inr (hnb x b' hb' h2))
      (h.dom.shape.blocks hso (fun x b hx => by
          have hk := hkeep x (by rw [hx]; rfl)
          cases hx' : HoonMap.get s'.g.blocks x with
          | none => rw [hx'] at hk; cases hk
          | some b' =>
            rcases hb x b' hx' with h1 | ⟨⟨h2, _⟩, _⟩
            · rw [hx] at h1; cases h1; exact ⟨[], rfl⟩
            · exact absurd (h.lab x b hx).1 (Nat.not_lt.2 h2))
        (fun x b hx hn => by
          cases ht : HoonMap.get s'.g.tags x with
          | none => rfl
          | some t =>
            have := htgo x (h.lab x b hx).1 (by rw [ht]; rfl)
            rw [hn] at this; cases this)
        h.soft.regs (fun r _ hx => by rw [hc]; exact hx)
        (fun _ c _ b hx => by
          have hk := hkeep c.plain (by rw [hx]; rfl)
          cases hx' : HoonMap.get s'.g.blocks c.plain with
          | none => rw [hx'] at hk; cases hk
          | some b' =>
            rcases hb c.plain b' hx' with h1 | ⟨⟨h2, _⟩, _⟩
            · rw [hx] at h1; cases h1; rfl
            · exact absurd (h.lab c.plain b hx).1 (Nat.not_lt.2 h2))
        (fun o c hc b' hb' p hp' => by
          rcases hb o b' hb' with h1 | ⟨⟨h2, _⟩, _⟩
          · exact Or.inr ⟨b', h1, hp'⟩
          · rw [h.soft_none h2] at hc; cases hc)
        (fun _ c _ b hx => by
          have hk := hkeep c.last (by rw [hx]; rfl)
          cases hx' : HoonMap.get s'.g.blocks c.last with
          | none => rw [hx'] at hk; cases hk
          | some b' =>
            rcases hb c.last b' hx' with h1 | ⟨⟨h2, _⟩, _⟩
            · rw [hx] at h1; cases h1; rfl
            · exact absurd (h.lab c.last b hx).1 (Nat.not_lt.2 h2))),
    h.soft.mono hso hsp hbo hre hkeep ?softl,
    zero_keep h.zero hbo (fun o b hb' => (hb o b hb').imp (fun h1 => by rw [h1]; rfl) (fun h2 => h2.1.1))⟩
  case lab =>
    intro o b hg
    rcases hb o b hg with h1 | ⟨h1, h2, _, _⟩
    · have := h.lab o b h1
      exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
    · exact ⟨h1.2, fun t ht => by rcases h2 t ht with h | h <;> omega⟩
  case acyc =>
    intro o b hg t ht
    rcases hb o b hg with h1 | ⟨h1, h2, _, _⟩
    · have ho := (h.lab o b h1).1
      have ht' := (h.lab o b h1).2 t ht
      simp only [ho, ht', ite_true]
      exact hrank o b h1 t ht
    · have ho : ¬ o < s.g.bo := by omega
      simp only [ho, ite_false]
      by_cases htb : t < s.g.bo
      · have := hM t htb
        simp only [htb, ite_true]
        omega
      · simp only [htb, ite_false]
        rcases h2 t ht with h | h <;> omega
  case acycS =>
    intro o e he hk
    rw [hso] at he
    have h1 : o < s.g.bo := h.key_lt he
    have h2 : e.out < s.g.bo := h.soft.out o e he hk
    simp only [h1, h2, ite_true]
    exact hrankS o e he hk
  case defs =>
    intro o b hg x hx
    rcases hb o b hg with h1 | ⟨_, _, h3, _⟩
    · have := h.defs o b h1 x hx; omega
    · exact h3 x hx
  case cond =>
    intro k e hk
    rw [hc] at hk
    have := h.cond k e hk; omega
  case uses =>
    intro o b hg x hx
    rcases hb o b hg with h1 | ⟨_, _, _, h4⟩
    · have := h.uses o b h1 x hx; omega
    · exact h4 x hx
  case softl =>
    intro l hl hn
    cases hg : HoonMap.get s'.g.blocks l with
    | none => rfl
    | some b =>
      rcases hb l b hg with h1 | ⟨h1, _⟩
      · rw [hn] at h1; cases h1
      · omega

/-- What `+fork-sure` leaves (lines 4903 to 4906): the state `sF` after it, from `s0`, for the goal
`[%next laz th]`.  Three new blocks: the copies at `o0` and `o1`, which hop with their registers to the join, and
the join, whose parameters are the registers of the sure part of `laz` and which hops to `th`.  The copies have
the shape of the need, on new registers, none twice.  Nothing else changes. -/
structure Forked (s0 sF : GenSf TM) (laz : Lazy LS) (th : Jmp) (o0 o1 : Nat) (sur0 sur1 : Sure LS) : Prop where
  ok : StOK sF
  o0_eq : o0 = s0.g.bo
  o1_eq : o1 = s0.g.bo + 1
  bo : sF.g.bo = s0.g.bo + 3
  re_le : s0.g.re ≤ sF.g.re
  cond : sF.g.cond = s0.g.cond
  tags : sF.g.tags = s0.g.tags
  soft : sF.soft = s0.soft
  sofp : sF.sofp = s0.sofp
  frame : ∀ o, o < s0.g.bo → HoonMap.get (unpM sF.g) o = HoonMap.get (unpM s0.g) o
  lok0 : sur0.lok = laz.sure.lok
  lok1 : sur1.lok = laz.sure.lok
  sh0 : Shape sur0.ned laz.sure.ned
  sh1 : Shape sur1.ned laz.sure.ned
  nd0 : (flattenNeed sur0.ned).Nodup
  nd1 : (flattenNeed sur1.ned).Nodup
  apart : ∀ x ∈ flattenNeed sur0.ned, x ∉ flattenNeed sur1.ned
  fresh : ∀ x, x ∈ flattenNeed sur0.ned ∨ x ∈ flattenNeed sur1.ned → s0.g.re ≤ x ∧ x < sF.g.re
  b0 : HoonMap.get (unpM sF.g) o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, s0.g.bo + 2⟩⟩
  b1 : HoonMap.get (unpM sF.g) o1 = some ⟨[], [], Termin.hop ⟨(flattenNeed sur1.ned).map some, s0.g.bo + 2⟩⟩
  bj : HoonMap.get (unpM sF.g) (s0.g.bo + 2) = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
  /-- the raw blocks: the three new ones, and the old ones as they were -/
  raw : ∀ o, HoonMap.get sF.g.blocks o =
    if o = s0.g.bo + 1 then some ⟨[], [], Termin.hop ⟨(flattenNeed sur1.ned).map some, s0.g.bo + 2⟩⟩
    else if o = s0.g.bo then some ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, s0.g.bo + 2⟩⟩
    else if o = s0.g.bo + 2 then some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
    else HoonMap.get s0.g.blocks o

/-- **`+fork-sure` in the pass of (HOME)**: the three new blocks name the registers of the copies, which are new.  The
parameters of the join are the registers of the sure part of the goal's need, which are in no family (`hfree`, from
(GOAL-FREE), for the field `par` of `Home`). -/
theorem Forked.fam {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok : StOK s0) (h : FamHome s0)
    (hfree : ∀ y ∈ flattenNeed laz.sure.ned, NoFam s0 y) :
    FamHome sF ∧ FamFr s0 sF ∧ FamKeep s0 sF := by
  obtain rfl := F.o0_eq
  obtain rfl := F.o1_eq
  refine h.newBlocks hok F.soft F.cond F.frame (fun x b hx hb y hy => ?_) (fun x b hx hb y hy => ?_)
  rotate_left
  · by_cases h0 : x = s0.g.bo
    · rw [h0, F.b0] at hb; cases hb
      first | cases hy | simp at hy
    · by_cases h1 : x = s0.g.bo + 1
      · rw [h1, F.b1] at hb; cases hb
        first | cases hy | simp at hy
      · by_cases h2 : x = s0.g.bo + 2
        · rw [h2, F.bj] at hb; cases hb
          exact hfree y hy
        · rw [F.ok.unpM_none (by rw [F.bo]; omega)] at hb; cases hb
  have key : ∀ (n : Need), (∀ z ∈ flattenNeed n, s0.g.re ≤ z) →
      y ∈ Opt.finRegs (Termin.hop ⟨(flattenNeed n).map some, s0.g.bo + 2⟩) → NoFam s0 y := by
    intro n hn hy
    simp [Opt.finRegs, Opt.jmpRegs] at hy
    exact NoFam.of_ge hok (hn y hy)
  by_cases h0 : x = s0.g.bo
  · rw [h0, F.b0] at hb; cases hb
    exact key sur0.ned (fun z hz => (F.fresh z (Or.inl hz)).1) (by simpa using hy)
  · by_cases h1 : x = s0.g.bo + 1
    · rw [h1, F.b1] at hb; cases hb
      exact key sur1.ned (fun z hz => (F.fresh z (Or.inr hz)).1) (by simpa using hy)
    · by_cases h2 : x = s0.g.bo + 2
      · rw [h2, F.bj] at hb; cases hb
        simp [Opt.finRegs, Opt.jmpRegs] at hy
      · rw [F.ok.unpM_none (by rw [F.bo]; omega)] at hb; cases hb

/-- **`+fork-sure` in the pass of (NAMES)**: the three new blocks name the registers of the copies, which are
new. -/
theorem Forked.names {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok : StOK s0) (R E : Nat → Prop) : Names s0 sF R E := by
  obtain rfl := F.o0_eq
  obtain rfl := F.o1_eq
  refine Names.newBlocks hok F.soft F.cond F.frame (fun x b hx hb y hy => Or.inl ?_) E
  have key : ∀ (n : Need), (∀ z ∈ flattenNeed n, s0.g.re ≤ z) →
      y ∈ Opt.finRegs (Termin.hop ⟨(flattenNeed n).map some, s0.g.bo + 2⟩) → s0.g.re ≤ y := by
    intro n hn hy
    simp [Opt.finRegs, Opt.jmpRegs] at hy
    exact hn y hy
  by_cases h0 : x = s0.g.bo
  · rw [h0, F.b0] at hb; cases hb
    exact key sur0.ned (fun z hz => (F.fresh z (Or.inl hz)).1) (by simpa using hy)
  · by_cases h1 : x = s0.g.bo + 1
    · rw [h1, F.b1] at hb; cases hb
      exact key sur1.ned (fun z hz => (F.fresh z (Or.inr hz)).1) (by simpa using hy)
    · by_cases h2 : x = s0.g.bo + 2
      · rw [h2, F.bj] at hb; cases hb
        simp [Opt.finRegs, Opt.jmpRegs] at hy
      · rw [F.ok.unpM_none (by rw [F.bo]; omega)] at hb; cases hb

/-- (K) over `+fork-sure`: the old blocks are as they were. -/
theorem Forked.celKeep {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) : CelKeep s0 sF :=
  CelKeep.ofOld fun o ho => by
    rw [F.raw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Forked.parKeep {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) : ParKeep s0 sF :=
  ParKeep.ofOld fun o ho => by
    rw [F.raw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The three new blocks of `+fork-sure` have no op: every label at or above the old `bo-gen` is guarded. -/
theorem Forked.celNew {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok : Lab s0) (o : Nat) (ho : s0.g.bo ≤ o) : CelLab sF o := by
  intro b hb
  rw [F.raw] at hb
  split at hb
  · cases hb; exact opsCel_nil
  · split at hb
    · cases hb; exact opsCel_nil
    · split at hb
      · cases hb; exact opsCel_nil
      · exact absurd (hok o b hb).1 (Nat.not_lt.2 ho)

/-- **(RAW-ONCE) of `+fork-sure`**: the two blocks of the copies define nothing; the join defines, as its parameters,
the registers of the sure part of the goal's need, which no block of the state defines (`hfr`, (ONCE) of the goal). -/
theorem Forked.rawOnce {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (h : RawOnceB s0)
    (hfr : DefFresh s0 (flattenNeed laz.sure.ned)) : RawOnceB sF := by
  have cs : ∀ o b, HoonMap.get sF.g.blocks o = some b →
      HoonMap.get s0.g.blocks o = some b ∨ (b.par = [] ∧ b.body = []) ∨
        (o = s0.g.bo + 2 ∧ b = ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩) := by
    intro o b hg
    rw [F.raw] at hg
    by_cases c1 : o = s0.g.bo + 1
    · rw [ite_eq_left c1] at hg; cases hg; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [ite_eq_right c1] at hg
    by_cases c0 : o = s0.g.bo
    · rw [ite_eq_left c0] at hg; cases hg; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [ite_eq_right c0] at hg
    by_cases c2 : o = s0.g.bo + 2
    · rw [ite_eq_left c2] at hg; exact Or.inr (Or.inr ⟨c2, (Option.some.inj hg).symm⟩)
    rw [ite_eq_right c2] at hg
    exact Or.inl hg
  have nodef : ∀ b : Blob, b.par = [] → b.body = [] → Opt.blockDefs b = [] := fun b h1 h2 => by
    unfold Opt.blockDefs; rw [h1, h2]; rfl
  refine h.fresh (fun o b hg => ?_) (fun o o' b b' hg hg' hn hn' r hr hr' => ?_)
  · rcases cs o b hg with h1 | ⟨h1, h2⟩ | ⟨_, h1⟩
    · exact Or.inl h1
    · refine Or.inr ⟨⟨by rw [h2]; exact List.nodup_nil, fun r hr => by rw [h1] at hr; cases hr⟩, ?_⟩
      rw [nodef b h1 h2]; exact defFresh_nil _
    · rw [h1]
      refine Or.inr ⟨blkOnceB_nil _ _, ?_⟩
      have e : Opt.blockDefs (⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ : Blob) =
          flattenNeed laz.sure.ned := by simp [Opt.blockDefs]
      rw [e]; exact hfr
  · rcases cs o b hg with h1 | ⟨h1, h2⟩ | ⟨e1, _⟩
    · exact absurd h1 hn
    · rw [nodef b h1 h2] at hr; cases hr
    · rcases cs o' b' hg' with h1' | ⟨h1', h2'⟩ | ⟨e1', _⟩
      · exact absurd h1' hn'
      · rw [nodef b' h1' h2'] at hr'; cases hr'
      · rw [e1, e1']

/-- (BLK-SHAPE) `+fork-sure`: the two copies hop with their registers to the join, which has as many parameters
(`Shape.length`), distinct when the registers of the sure part of the goal's need are; the join hops to the
goal's target without arguments.  Owed by the caller: the target is below `bo-gen` and has no parameter. -/
theorem Forked.shape {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok : Lab s0) (h : BlkShape s0)
    (hnd : (flattenNeed laz.sure.ned).Nodup) (hth : th.there < s0.g.bo)
    (hthb : ∀ b2, HoonMap.get s0.g.blocks th.there = some b2 → b2.par = [])
    (hnc : ∀ x ∈ flattenNeed laz.sure.ned, HoonMap.get s0.g.cond x = none)
    (hthc : CelLab s0 th.there) (hfr : DefFresh s0 (flattenNeed laz.sure.ned)) : BlkShape sF := by
  have gbo : HoonMap.get sF.g.blocks (s0.g.bo + 2) =
      some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [F.raw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have nsm : ∀ l : List Nat, Option.none ∉ l.map some := by
    intro l hm
    obtain ⟨x, _, hx⟩ := List.mem_map.1 hm
    cases hx
  -- (BLK-CEL): the three new blocks have no op; the parameters of the join are no proxies
  have hC : BlkCel sF := h.cel.fresh F.cond
    (fun o b hb => by
      have := (hok o b hb).1
      rw [F.raw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hb)
    (fun o b hg => by
      rw [F.raw] at hg
      split at hg
      · cases hg; exact Or.inr ⟨fun d hd => by simp [Opt.blockDefs] at hd, BodyCel.nil _⟩
      · split at hg
        · cases hg; exact Or.inr ⟨fun d hd => by simp [Opt.blockDefs] at hd, BodyCel.nil _⟩
        · split at hg
          · cases hg; exact Or.inr ⟨fun d hd => hnc d (by simpa [Opt.blockDefs] using hd), BodyCel.nil _⟩
          · exact Or.inl hg)
  have hM : (∀ t, HoonMap.get sF.soft t = none) → MonoC sF := fun hs =>
    (h.monoC (fun t => by have := hs t; rw [F.soft] at this; exact this)).stepE F.cond (fun o b hg => by
      rw [F.raw] at hg
      split at hg
      · cases hg
        exact Or.inr ⟨opsCel_nil, Or.inr (fun t ht => by
          simp [finTargets] at ht; subst ht; exact F.celNew hok _ (by omega))⟩
      · split at hg
        · cases hg
          exact Or.inr ⟨opsCel_nil, Or.inr (fun t ht => by
            simp [finTargets] at ht; subst ht; exact F.celNew hok _ (by omega))⟩
        · split at hg
          · cases hg
            exact Or.inr ⟨opsCel_nil, Or.inr (fun t ht => by
              simp [finTargets] at ht; subst ht; exact F.celKeep _ hth hthc)⟩
          · exact Or.inl hg)
  refine h.fresh hok ?_ ?_ hC hM (F.rawOnce h.once hfr)
  · intro o ho
    cases hb : HoonMap.get s0.g.blocks o with
    | none => rw [hb] at ho; cases ho
    | some b =>
      have := (hok o b hb).1
      rw [F.raw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hb]; rfl
  · intro o b hg
    rw [F.raw] at hg
    split at hg
    · cases hg
      exact Or.inr ⟨by omega, newOK_hop (t := ⟨(flattenNeed sur1.ned).map some, s0.g.bo + 2⟩) (by simp) rfl (nsm _)
        (jmpOK_blk gbo (by simp [F.sh1.length]))⟩
    · split at hg
      · cases hg
        exact Or.inr ⟨by omega, newOK_hop (t := ⟨(flattenNeed sur0.ned).map some, s0.g.bo + 2⟩) (by simp) rfl
          (nsm _) (jmpOK_blk gbo (by simp [F.sh0.length]))⟩
      · split at hg
        · cases hg
          refine Or.inr ⟨by omega, newOK_hop (t := ⟨[], th.there⟩) hnd rfl (by simp)
            (jmpOK_nil rfl fun b2 h2 => ?_)⟩
          have h2' : HoonMap.get sF.g.blocks th.there = some b2 := h2
          rw [F.raw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h2'
          exact hthb b2 h2'
        · exact Or.inl hg

/-- (JUMPS) of `+fork-sure`: the copies hop to the join, the join to the goal's target. -/
theorem Forked.jmps {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) : Jmps s0 sF (fun t => t = th.there) := by
  intro t ht hn h
  refine ⟨fun o b hb => ?_, fun o e he => h.out o e (by rw [← F.soft]; exact he)⟩
  rw [F.raw o] at hb
  split at hb
  · cases hb; simp [finTargets]; omega
  · split at hb
    · cases hb; simp [finTargets]; omega
    · split at hb
      · cases hb; simp [finTargets]; exact hn
      · exact h.blk o b hb

/-- (EPI-DOM) of `+fork-sure`: three blocks of the spine; the copies hop to the join, the join to the goal's
target. -/
theorem Forked.ej {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok : StOK s0) : EJ s0.g.bo s0 sF (fun t => t = th.there) :=
  EJ.news hok.elt F.soft
    (fun o ho => by rw [F.raw o, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun o b ho hb t ht => by
      rw [F.raw o] at hb
      split at hb
      · cases hb; simp [finTargets] at ht; left; omega
      · split at hb
        · cases hb; simp [finTargets] at ht; left; omega
        · split at hb
          · cases hb; simp [finTargets] at ht; exact Or.inr ht
          · have := (hok.lab o b hb).1; omega)

/-- (DEFS) of `+fork-sure`: the join has the registers of the goal's sure need as its parameters, and nothing
else is written. -/
theorem Forked.nodef {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1)
    (hnc : ∀ x ∈ flattenNeed laz.sure.ned, HoonMap.get s0.g.cond x = none) {x : Nat} (h : NoDef s0 x)
    (hx : x ∉ flattenNeed laz.sure.ned) : NoDef sF x := by
  refine NoDef.of_raw (fun o b hb d hd => ?_) (fun o c hc => h.pro o c (by rw [← F.soft]; exact hc))
    (fun o c hc => h.req o c (by rw [← F.soft]; exact hc))
  rw [F.raw o] at hb
  split at hb
  · cases hb; simp [Opt.blockDefs] at hd
  · split at hb
    · cases hb; simp [Opt.blockDefs] at hd
    · split at hb
      · cases hb
        have hd' : d ∈ flattenNeed laz.sure.ned := by simpa [Opt.blockDefs] using hd
        have : unproxy sF.g.cond d = d := by unfold unproxy; rw [F.cond, hnc d hd']
        rw [this]; exact fun e => hx (e ▸ hd')
      · rw [F.cond]; exact h.blk_raw hb d hd

/-- After `+fork-sure` nothing jumps to the copy at `o-0`. -/
theorem Forked.noJmp0 {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok0 : StOK s0) (hth : th.there < s0.g.bo) :
    NoJmp sF s0.g.bo := by
  refine ⟨fun o b hb => ?_, fun o e he hk => ?_⟩
  · rw [F.raw o] at hb
    split at hb
    · cases hb; simp [finTargets]
    · split at hb
      · cases hb; simp [finTargets]
      · split at hb
        · cases hb; simp [finTargets]; omega
        · intro hm; have := (hok0.lab o b hb).2 _ hm; omega
  · rw [F.soft] at he; have := hok0.soft.out o e he hk; omega

/-- After `+fork-sure` nothing jumps to the copy at `o-1`. -/
theorem Forked.noJmp1 {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok0 : StOK s0) (hth : th.there < s0.g.bo) :
    NoJmp sF (s0.g.bo + 1) := by
  refine ⟨fun o b hb => ?_, fun o e he hk => ?_⟩
  · rw [F.raw o] at hb
    split at hb
    · cases hb; simp [finTargets]
    · split at hb
      · cases hb; simp [finTargets]
      · split at hb
        · cases hb; simp [finTargets]; omega
        · intro hm; have := (hok0.lab o b hb).2 _ hm; omega
  · rw [F.soft] at he; have := hok0.soft.out o e he hk; omega

/-- **`RunS` across a frame on a closed set of blocks**.  The state `s'` has the open code of `s` at the
blocks of `C`, a set closed under the jumps of `s` and of its soft calls; the run from a block of `C` is the same in
both. -/
theorem RunS_frameC {s s' : GenSf TM} (C : Nat → Prop) (hC : ∀ x, C x → x < s.g.bo)
    (hcl : ∀ o b, C o → HoonMap.get (unpM s.g) o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : ∀ o e, C o → HoonMap.get s.soft o = some e → e.kin ≠ 1 → C e.out)
    (hfr : ∀ o, C o → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace)
    (hsto : w'.store = w.store) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w'.frames) (rq ++ w.frames) x)
    (hrq : ∀ x, x < s.g.bo → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x)))
    (t : Jmp) (ht : C t.there) : RunS (gul := gul) w' s' t rq' = RunS (gul := gul) w s t rq := by
  rw [RunS_eq, RunS_eq, hO, hst, htr, hsto]
  congr 1
  refine runSoft_frame C hfr (fun x hx => hrq x (hC x hx)) (fun x hx => (hX x (hC x hx)).same _ _) hcl ?_
    _ _ _ _ ht
  intro o ho st m tr st' m' tr' j' h
  simp only [softX] at h
  cases he : HoonMap.get s.soft o with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨hk, rfl⟩ := softJump_target h
    exact hXc o e ho he hk

/-- `Forked` of a state with the three blocks. -/
theorem forked_of {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {n0 n1 : Need} (hok : StOK s0)
    (hG : GoalN s0 laz th) (hdr : sF.g.drop = false) (hbo : sF.g.bo = s0.g.bo + 3)
    (hco : sF.g.cond = s0.g.cond) (htg : sF.g.tags = s0.g.tags) (hso : sF.soft = s0.soft)
    (hsp : sF.sofp = s0.sofp)
    (hbl : sF.g.blocks = HoonMap.put (HoonMap.put (HoonMap.put s0.g.blocks (s0.g.bo + 2)
        ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩) s0.g.bo
        ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s0.g.bo + 2⟩⟩) (s0.g.bo + 1)
        ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s0.g.bo + 2⟩⟩)
    (hre : s0.g.re ≤ sF.g.re) (sh0 : Shape n0 laz.sure.ned) (sh1 : Shape n1 laz.sure.ned)
    (nd0 : (flattenNeed n0).Nodup) (nd1 : (flattenNeed n1).Nodup)
    (apart : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed n1)
    (fresh : ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → s0.g.re ≤ x ∧ x < sF.g.re) :
    Forked s0 sF laz th s0.g.bo (s0.g.bo + 1) ⟨n0, laz.sure.lok⟩ ⟨n1, laz.sure.lok⟩ := by
  have hget : ∀ o, HoonMap.get sF.g.blocks o =
      if o = s0.g.bo + 1 then some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s0.g.bo + 2⟩⟩
      else if o = s0.g.bo then some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s0.g.bo + 2⟩⟩
      else if o = s0.g.bo + 2 then some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
      else HoonMap.get s0.g.blocks o := by
    intro o; rw [hbl]; simp only [HoonMap.get_put]
  have g1 : HoonMap.get sF.g.blocks (s0.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s0.g.bo + 2⟩⟩ := by rw [hget, ite_eq_left rfl]
  have g0 : HoonMap.get sF.g.blocks s0.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s0.g.bo + 2⟩⟩ := by
    rw [hget, ite_eq_right (show ¬ s0.g.bo = s0.g.bo + 1 by omega), ite_eq_left rfl]
  have gj : HoonMap.get sF.g.blocks (s0.g.bo + 2) =
      some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [hget, ite_eq_right (show ¬ s0.g.bo + 2 = s0.g.bo + 1 by omega), ite_eq_right (show ¬ s0.g.bo + 2 = s0.g.bo by omega),
      ite_eq_left rfl]
  have gold : ∀ o, o < s0.g.bo → HoonMap.get sF.g.blocks o = HoonMap.get s0.g.blocks o := fun o ho => by
    rw [hget, ite_eq_right (show ¬ o = s0.g.bo + 1 by omega), ite_eq_right (show ¬ o = s0.g.bo by omega),
      ite_eq_right (show ¬ o = s0.g.bo + 2 by omega)]
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s0.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hnedlt : ∀ x ∈ flattenNeed laz.sure.ned, x < s0.g.re := fun x hx =>
    hG.regs x (mem_lazyRegs.2 (Or.inl hx))
  have hu0 : ∀ x, s0.g.re ≤ x → unproxy sF.g.cond x = x := fun x hx => by
    rw [hco]; exact unproxy_fix (cond_none_of_ge hok hx)
  have hun : ∀ x ∈ flattenNeed laz.sure.ned, unproxy sF.g.cond x = x := fun x hx => by
    rw [hco]; exact unproxy_fix (hG.ncond x (mem_lazyRegs.2 (Or.inl hx)))
  have hok' : StOK sF := by
    refine StOK_grow hok hdr (by omega) hre hco hso hsp (fun x => if x = s0.g.bo + 2 then 0 else 1)
      (fun o ho => by
        cases hb : HoonMap.get s0.g.blocks o with
        | none => rw [hb] at ho; cases ho
        | some b => rw [gold o (hok.lab o b hb).1, hb]; rfl) ?_
      (fun x t ht => by rw [htg] at ht; have := hok.tagl x t ht; omega)
      (fun o b hg ho t ht => by
        rw [hget] at hg
        by_cases h1 : o = s0.g.bo + 1
        · rw [ite_eq_left h1] at hg; cases hg
          simp only [finTargets, List.mem_singleton] at ht
          subst ht; exact hok.soft_none (by omega)
        rw [ite_eq_right h1] at hg
        by_cases h2 : o = s0.g.bo
        · rw [ite_eq_left h2] at hg; cases hg
          simp only [finTargets, List.mem_singleton] at ht
          subst ht; exact hok.soft_none (by omega)
        rw [ite_eq_right h2] at hg
        by_cases h3 : o = s0.g.bo + 2
        · rw [ite_eq_left h3] at hg; cases hg
          simp only [finTargets, List.mem_singleton] at ht
          subst ht; exact hG.th_soft
        rw [ite_eq_right h3] at hg
        have := (hok.lab o b hg).1; omega)
      (fun x _ h => by rw [htg] at h; exact h)
    intro o b hg
    rw [hget] at hg
    by_cases h1 : o = s0.g.bo + 1
    · rw [ite_eq_left h1] at hg
      cases hg
      subst h1
      refine Or.inr ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
      · intro t ht
        simp only [finTargets, List.mem_singleton] at ht
        subst ht
        exact Or.inr ⟨by omega, by simp⟩
      · intro x hx; simp [Opt.blockDefs] at hx
      · intro x hx
        simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hx
        exact (fresh x (Or.inr hx)).2
    rw [ite_eq_right h1] at hg
    by_cases h2 : o = s0.g.bo
    · rw [ite_eq_left h2] at hg
      cases hg
      subst h2
      refine Or.inr ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
      · intro t ht
        simp only [finTargets, List.mem_singleton] at ht
        subst ht
        exact Or.inr ⟨by omega, by simp⟩
      · intro x hx; simp [Opt.blockDefs] at hx
      · intro x hx
        simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hx
        exact (fresh x (Or.inl hx)).2
    rw [ite_eq_right h2] at hg
    by_cases h3 : o = s0.g.bo + 2
    · rw [ite_eq_left h3] at hg
      cases hg
      subst h3
      refine Or.inr ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
      · intro t ht
        simp only [finTargets, List.mem_singleton] at ht
        subst ht
        exact Or.inl htt
      · intro x hx
        simp only [Opt.blockDefs, List.filterMap_nil, List.append_nil, List.mem_append, or_self] at hx
        have := hnedlt x hx; omega
      · intro x hx; simp [Opt.finRegs, Opt.jmpRegs] at hx
    rw [ite_eq_right h3] at hg
    exact Or.inl hg
  refine ⟨hok', rfl, rfl, hbo, hre, hco, htg, hso, hsp, ?_, rfl, rfl, sh0, sh1, nd0, nd1, apart, fresh, ?_, ?_, ?_, hget⟩
  · intro o ho
    rw [get_unpM, get_unpM, gold o ho, hco]
  · rw [get_unpM, g0]
    show some (renBlob (unproxy sF.g.cond) _) = _
    rw [renBlob_copy _ _ _ (fun x hx => hu0 x (fresh x (Or.inl hx)).1)]
  · rw [get_unpM, g1]
    show some (renBlob (unproxy sF.g.cond) _) = _
    rw [renBlob_copy _ _ _ (fun x hx => hu0 x (fresh x (Or.inr hx)).1)]
  · rw [get_unpM, gj]
    show some (renBlob (unproxy sF.g.cond) _) = _
    rw [renBlob_joinB _ _ _ hun]

/-- The steps before the branches (lines 4903 to 4914): the labels `o-0` and `o-1`, `+fork-sure`, the id of the
region of the branches. -/
def ForkSteps (sur : Sure LS) (t : Nat) (s0 sF : GenSf TM) (o0 o1 : Nat) (sur0 sur1 : Sure LS) (rid : Nat) :
    Prop :=
  ∃ sa sb sc, liftS oo s0 = some (o0, sa) ∧ liftS oo sa = some (o1, sb) ∧
    liftS (forkSure sur t o0 o1) sb = some ((sur0, sur1), sc) ∧ liftS idM sc = some (rid, sF)

/-- **The law of `+fork-sure` on the state**: in a well-formed state, for a goal with a need, the steps give
`Forked`. -/
theorem ForkSteps.eval {laz : Lazy LS} {th : Jmp} {s0 sF : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    {rid : Nat} (h : ForkSteps laz.sure th.there s0 sF o0 o1 sur0 sur1 rid) (hok : StOK s0)
    (hG : GoalN s0 laz th) : Forked s0 sF laz th o0 o1 sur0 sur1 ∧ rid = s0.g.id ∧ sF.g.id = s0.g.id + 1 := by
  obtain ⟨sa, sb, sc, e1, e2, e3, e4⟩ := h
  have e1' : some (s0.g.bo, (⟨{ s0.g with bo := s0.g.bo + 1 }, s0.soft, s0.sofp⟩ : GenSf TM)) = some (o0, sa) := e1
  cases e1'
  have e2' : some (s0.g.bo + 1, (⟨{ s0.g with bo := s0.g.bo + 1 + 1 }, s0.soft, s0.sofp⟩ : GenSf TM)) = some (o1, sb) := e2
  cases e2'
  obtain ⟨gc, e3', rfl⟩ := liftS_some e3
  have e4' : some (gc.id, (⟨{ gc with id := gc.id + 1 }, s0.soft, s0.sofp⟩ : GenSf TM)) = some (rid, sF) := e4
  cases e4'
  unfold forkSure at e3'
  obtain ⟨⟨n0, n1⟩, g1, a1, a2⟩ := bindC_some e3'
  have a2' : some (((⟨n0, laz.sure.lok⟩ : Sure LS), (⟨n1, laz.sure.lok⟩ : Sure LS)), g1) =
      some ((sur0, sur1), gc) := a2
  cases a2'
  unfold forkNeed at a1
  obtain ⟨⟨m0, m1⟩, g2, b1, b2⟩ := bindC_some a1
  obtain ⟨hg2, hre2, sh0, sh1, nd0, nd1, hap, hfresh⟩ := forkNeedGo_sem _ _ _ _ _ b1
  have hbo2 : g2.bo = s0.g.bo + 1 + 1 := by rw [hg2]
  have hdr2 : g2.drop = false := by rw [hg2]; exact hok.nodrop
  have hbl2 : g2.blocks = s0.g.blocks := by rw [hg2]
  have hco2 : g2.cond = s0.g.cond := by rw [hg2]
  have htg2 : g2.tags = s0.g.tags := by rw [hg2]
  have b2' : some ((m0, m1), ({ g2 with bo := g2.bo + 1, blocks := (HoonMap.put (HoonMap.put (HoonMap.put g2.blocks
      g2.bo ⟨flattenNeed laz.sure.ned, [], Termin.hop (jmp0 th.there)⟩) s0.g.bo
      ⟨[], [], Termin.hop ⟨(flattenNeed m0).map some, g2.bo⟩⟩) (s0.g.bo + 1)
      ⟨[], [], Termin.hop ⟨(flattenNeed m1).map some, g2.bo⟩⟩) } : Gen TM)) = some ((n0, n1), gc) := by
    rw [← b2]
    simp [emit, oo, emir, bind, StateT.bind, pure, StateT.pure, hdr2]
  cases b2'
  have hid2 : g2.id = s0.g.id := by rw [hg2]
  refine ⟨forked_of hok hG hdr2 (by show g2.bo + 1 = s0.g.bo + 3; omega) hco2 htg2 rfl rfl ?_ hre2 sh0 sh1 nd0 nd1 hap
    hfresh, hid2, by show g2.id + 1 = s0.g.id + 1; rw [hid2]⟩
  show HoonMap.put (HoonMap.put (HoonMap.put g2.blocks g2.bo _) _ _) _ _ = _
  rw [hbl2, hbo2]
  rfl

/-! ## 4. The steps of the model -/

/-- The steps of the path before `+copy`: `+fork-sure`, the two branches toward the copies in their region,
`+sect`, the test toward `[%pick yes nuh]`. -/
structure SixNSteps (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s0 : GenSf TM) (o0 o1 : Nat) (sur0 sur1 : Sure LS) (rid : Nat)
    (sF : GenSf TM) (nex1 : NextL LS) (s2 : GenSf TM) (nex0 : NextL LS) (s3 : GenSf TM)
    (res : Lazy LS × Nat × Nat) (s5 : GenSf TM) (nexCond : NextL LS) (s6 : GenSf TM) : Prop where
  hf : ForkSteps laz.sure th.there s0 sF o0 o1 sur0 sur1 rid
  h1 : rr (CGoalL.next (ofSure sur1) (jmp0 o1)) (rid :: region) sF = some (nex1, s2)
  h0 : rq (CGoalL.next (ofSure sur0) (jmp0 o0)) (rid :: region) s2 = some (nex0, s3)
  hsect : liftS (sect nex0 nex1 o0 o1 (rid :: region) sF.g.cond s2.g.cond) s3 = some (res, s5)
  hc : rp (CGoalL.pick (jmp0 res.2.1) (jmp0 res.2.2)) region s5 = some (nexCond, s6)

/-- The path of the model at `mono` `|`, step by step. -/
theorem sixN_steps (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS rp rq rr laz th region s0 = some (nex, s7)) :
    ∃ o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 nexCond s6,
      SixNSteps rp rq rr laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 nexCond s6 ∧
      copyLS nexCond res.1 s6 = some (nex, s7) := by
  unfold sixNextSimpleCS at h
  obtain ⟨o0, sa, e1, h⟩ := bind_some h
  obtain ⟨o1, sb, e2, h⟩ := bind_some h
  obtain ⟨⟨sur0, sur1⟩, sc, e3, h⟩ := bind_some h
  obtain ⟨rid, sF, e4, h⟩ := bind_some h
  obtain ⟨cB, sF', e5, h⟩ := bind_some h
  obtain ⟨ecB, esF⟩ := getCond_eq e5
  rw [ecB, esF] at h
  obtain ⟨nex1, s2, h1, h⟩ := bind_some h
  obtain ⟨cW, s2', e6, h⟩ := bind_some h
  obtain ⟨ecW, es2⟩ := getCond_eq e6
  rw [ecW, es2] at h
  obtain ⟨nex0, s3, h0, h⟩ := bind_some h
  obtain ⟨res, s5, hs, h⟩ := bind_some h
  obtain ⟨lz, yes, nuh⟩ := res
  obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
  exact ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, (lz, yes, nuh), s5, nexCond, s6,
    ⟨⟨sa, sb, sc, e1, e2, e3, e4⟩, h1, h0, hs, hc⟩, h⟩

/-- The path of the model at `mono` `&`, step by step: the same steps, every one on the code alone. -/
theorem sixN_steps_H (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS))
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextSimpleC rp rq rr laz th region) s0 = some (nex, s7)) :
    ∃ o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 nexCond s6,
      SixNSteps (fun g rg => liftS (rp g rg)) (fun g rg => liftS (rq g rg)) (fun g rg => liftS (rr g rg))
        laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 nexCond s6 ∧
      liftS (copyL nexCond res.1) s6 = some (nex, s7) := by
  unfold sixNextSimpleC at h
  rw [liftS_bind] at h
  obtain ⟨o0, sa, e1, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨o1, sb, e2, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨⟨sur0, sur1⟩, sc, e3, h⟩ := bind_some h
  try dsimp only at h
  rw [liftS_bind] at h
  obtain ⟨rid, sF, e4, h⟩ := bind_some h
  try dsimp only at h
  rw [liftS_bind] at h
  obtain ⟨cB, sF', e5, h⟩ := bind_some h
  obtain ⟨ecB, esF⟩ := getCond_eq e5
  rw [ecB, esF] at h
  rw [liftS_bind] at h
  obtain ⟨nex1, s2, h1, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨cW, s2', e6, h⟩ := bind_some h
  obtain ⟨ecW, es2⟩ := getCond_eq e6
  rw [ecW, es2] at h
  rw [liftS_bind] at h
  obtain ⟨nex0, s3, h0, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨res, s5, hs, h⟩ := bind_some h
  obtain ⟨lz, yes, nuh⟩ := res
  try dsimp only at h
  rw [liftS_bind] at h
  obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
  exact ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, (lz, yes, nuh), s5, nexCond, s6,
    ⟨⟨sa, sb, sc, e1, e2, e3, e4⟩, h1, h0, hs, hc⟩, h⟩

/-! ## 5. The case -/

/-- `+fork-sure` as the three blocks that the view clauses read (`Total.ForkSure` of `RunVwSix.lean`): the copies hop
with their new registers to the join, whose parameters are the sure registers of the goal's need, old registers that
are no proxies. -/
theorem Forked.forkSure {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th o0 o1 sur0 sur1) (hok0 : StOK s0) (hG : GoalN s0 laz th) :
    Total.ForkSure s0 sF (flattenNeed sur0.ned) (flattenNeed sur1.ned) (flattenNeed laz.sure.ned) th.there :=
  { ok := F.ok
    bo := F.bo
    re_le := F.re_le
    cond := F.cond
    soft := F.soft
    sofp := F.sofp
    raw := F.raw
    fresh := fun x hx => (F.fresh x hx).1
    pj_lt := fun x hx => hG.regs x (mem_lazyRegs.2 (Or.inl hx))
    pj_nc := fun x hx => hG.ncond x (mem_lazyRegs.2 (Or.inl hx))
    t_lt := by
      obtain ⟨bt, hbt, _⟩ := hG.th_blk
      exact unpM_lt hok0 (by rw [hbt]; rfl) }

set_option maxHeartbeats 1600000 in
/-- **The path after its steps**: `PostN` and `RunEqNA` of the `%6`, whatever soft calls are open, for a goal
whose need has no entry at a soft label.
The three runs `rp`, `rq`, `rr` are any runs that have (RUN): `p` toward a goal without a need, `q` and `r`
toward a goal with one that meets `G`, which every need without entries does.  The `then` handed back is a new
block. -/
theorem six_next_main (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm)
    {mp : Rets} (hp : RunLawGA ans gul (Ents E) pre rp env code p mp)
    (hq : RunLawNGA ans gul (Ents E) pre rq env code q) (hr : RunLawNGA ans gul (Ents E) pre rr env code r) (laz : Lazy LS)
    (th : Jmp)
    (region : List Nat)
    (hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true)
    {s0 : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS} {rid : Nat} {sF : GenSf TM} {nex1 : NextL LS}
    {s2 : GenSf TM} {nex0 : NextL LS} {s3 : GenSf TM} {res : Lazy LS × Nat × Nat} {s5 : GenSf TM}
    {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixNSteps rp rq rr laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM)
    (hlast : liftS (copyL nexCond res.1) s6 = some (nex, s7))
    (hp0 : pre s0) (hok0 : StOK s0) (hG : GoalN s0 laz th) (hns : NoSoftEnt s0 laz)
    (hst : StatPre s0 (CGoalL.next laz th) region) :
    pre s7 ∧ PostN s0 s7 laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th s0 s7 nex ∧
      Ents E s7 nex.laz ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨hf, h1, h0, hsect, hc⟩ := st
  -- `+fork-sure`
  obtain ⟨F, hrid, hidF⟩ := hf.eval hok0 hG
  obtain rfl := F.o0_eq
  obtain rfl := F.o1_eq
  have hbF := F.bo
  have hreF := F.re_le
  have hnl : NoPNN laz.sure.ned := (hst.norm laz (List.mem_singleton.2 rfl)).1
  have hbl : NoBNN laz.sure.ned := (hst.normB laz (List.mem_singleton.2 rfl)).1
  have hxl : laxIn false laz.sure.ned = true := (laxOK_iff.1 (hst.lax laz (List.mem_singleton.2 rfl))).1
  have hpF : pre sF := hpre.same F.soft hp0
  -- the no branch, toward the copy at `o-1`
  have G1 : GoalN sF (ofSure sur1) (jmp0 (s0.g.bo + 1)) :=
    { th_args := rfl
      th_blk := ⟨_, F.b1, rfl⟩
      th_soft := by
        show HoonMap.get sF.soft (s0.g.bo + 1) = none
        rw [F.soft]; exact hok0.soft_none (by omega)
      own := OwnG.ofSure _ ((Own.of_ge hok0 (show s0.g.bo ≤ s0.g.bo + 1 from Nat.le_succ _)).same F.soft)
      cel := CelG.ofSure _ (F.celNew hok0.toLab _ (Nat.le_succ _))
      ent := fun q hq => by cases hq
      regs := fun x hx => by rw [lazyRegs_ofSure] at hx; exact (F.fresh x (Or.inr hx)).2
      nodup := by rw [lazyRegs_ofSure]; exact F.nd1
      once := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        have hf := (F.fresh x (Or.inr hx)).1
        exact F.nodef (fun y hy => hG.ncond y (mem_lazyRegs.2 (Or.inl hy))) (NoDef.of_ge hok0 hf)
          (fun hy => by have := hG.regs x (mem_lazyRegs.2 (Or.inl hy)); omega)
      ncond := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        rw [F.cond]
        exact cond_none_of_ge hok0 (F.fresh x (Or.inr hx)).1 }
  obtain ⟨hp2, P1, E1, g1⟩ := hr _ _ _ sF s2 nex1 h1 hpF F.ok G1 (Ents.ofSure _ _ _)
    (StatPre.of_sure (F.sh1.noPNN hnl) (F.sh1.laxIn false hxl) (F.sh1.noBNN hbl))
  have hle1 := P1.bo_le
  have hre1 := P1.re_le
  -- the target `o-1` of the no branch is excused in its frame, and `o-0` in the frame of the yes branch
  have hno1 : ∀ o, o < sF.g.bo → o ≠ s0.g.bo + 1 → HoonMap.get (unpM s2.g) o = HoonMap.get (unpM sF.g) o :=
    fun o ho hne => P1.frame o ho (fun h => absurd h hne) (fun q hq => by cases hq) (fun ⟨q, hq, _⟩ => by cases hq)
  have hth0 : th.there < s0.g.bo := by
    obtain ⟨bt, hbt, _⟩ := hG.th_blk
    exact unpM_lt hok0 (by rw [hbt]; rfl)
  -- (JUMPS): the code of the no branch makes no jump to `o-0`
  have hNJ : NoJmp s2 s0.g.bo := P1.jumps s0.g.bo (by omega) (fun h => by
    have h' : s0.g.bo = s0.g.bo + 1 := h
    omega) (F.noJmp0 hok0 hth0)
  have ht1n : s0.g.bo + 1 ≤ nex1.th.there := by
    rcases P1.th_new with h | h
    · omega
    · rw [h]; exact Nat.le_refl _
  have hso1 : ∀ o, o < sF.g.bo → HoonMap.get s2.soft o = HoonMap.get sF.soft o :=
    fun o ho => P1.soft_old o ho (fun q hq => by cases hq)
  have hsp1 : ∀ l, l < sF.g.bo → HoonMap.get s2.sofp l = HoonMap.get sF.sofp l :=
    fun l hl => P1.sofp_old l hl (fun q hq => by cases hq)
  have c1 : ∀ k e, HoonMap.get s2.g.cond k = some e →
      HoonMap.get s0.g.cond k = some e ∨ (sF.g.re ≤ k ∧ (rid :: region) <:+ e.2) := by
    intro k e h
    rcases P1.cond k e h with h | ⟨h, h' | ⟨q, hq, _⟩⟩
    · exact Or.inl (by rw [← F.cond]; exact h)
    · exact Or.inr ⟨h, h'⟩
    · cases hq
  -- the yes branch, toward the copy at `o-0`
  have G0 : GoalN s2 (ofSure sur0) (jmp0 s0.g.bo) :=
    { th_args := rfl
      th_blk := ⟨_, by
        show HoonMap.get (unpM s2.g) s0.g.bo = _
        rw [hno1 s0.g.bo (by omega) (by omega)]; exact F.b0, rfl⟩
      th_soft := by
        show HoonMap.get s2.soft s0.g.bo = none
        rw [hso1 _ (by omega), F.soft]; exact hok0.soft_none (Nat.le_refl _)
      own := OwnG.ofSure _ (P1.own.old.1 _ (show s0.g.bo < sF.g.bo by omega)
        ((Own.of_ge hok0 (Nat.le_refl _)).same F.soft))
      cel := CelG.ofSure _ (P1.celKeep _ (show s0.g.bo < sF.g.bo by omega) (F.celNew hok0.toLab _ (Nat.le_refl _)))
      ent := fun q hq => by cases hq
      regs := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        have := (F.fresh x (Or.inl hx)).2; omega
      nodup := by rw [lazyRegs_ofSure]; exact F.nd0
      once := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        have hf := F.fresh x (Or.inl hx)
        exact P1.defs x hf.2 (fun hy => by rw [lazyRegs_ofSure] at hy; exact F.apart x hx hy)
          (F.nodef (fun y hy => hG.ncond y (mem_lazyRegs.2 (Or.inl hy))) (NoDef.of_ge hok0 hf.1)
            (fun hy => by have := hG.regs x (mem_lazyRegs.2 (Or.inl hy)); omega))
      ncond := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        have hfx := F.fresh x (Or.inl hx)
        cases e : HoonMap.get s2.g.cond x with
        | none => rfl
        | some v =>
          rcases c1 x v e with h | h
          · rw [cond_none_of_ge hok0 hfx.1] at h; cases h
          · omega }
  obtain ⟨hp3, P0, E0, g0⟩ := hq _ _ _ s2 s3 nex0 h0 hp2 P1.ok G0 (Ents.ofSure _ _ _)
    (StatPre.of_sure (F.sh0.noPNN hnl) (F.sh0.laxIn false hxl) (F.sh0.noBNN hbl))
  have hle0 := P0.bo_le
  have hre0 := P0.re_le
  have hno0 : ∀ o, o < s2.g.bo → o ≠ s0.g.bo → HoonMap.get (unpM s3.g) o = HoonMap.get (unpM s2.g) o :=
    fun o ho hne => P0.frame o ho (fun h => absurd h hne) (fun q hq => by cases hq) (fun ⟨q, hq, _⟩ => by cases hq)
  have ht0n : s0.g.bo ≤ nex0.th.there := by
    rcases P0.th_new with h | h
    · omega
    · rw [h]; exact Nat.le_refl _
  have hso0 : ∀ o, o < s2.g.bo → HoonMap.get s3.soft o = HoonMap.get s2.soft o :=
    fun o ho => P0.soft_old o ho (fun q hq => by cases hq)
  have hsp0 : ∀ l, l < s2.g.bo → HoonMap.get s3.sofp l = HoonMap.get s2.sofp l :=
    fun l hl => P0.sofp_old l hl (fun q hq => by cases hq)
  have c0 : ∀ k e, HoonMap.get s3.g.cond k = some e →
      HoonMap.get s2.g.cond k = some e ∨ (s2.g.re ≤ k ∧ (rid :: region) <:+ e.2) := by
    intro k e h
    rcases P0.cond k e h with h | ⟨h, h' | ⟨q, hq, _⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
    · cases hq
  -- `+sect` threads nothing: every proxy of the branches is inside their region
  obtain ⟨ha0, ha1, hres, hs5⟩ := sect_plain nex0 nex1 _ _ rid region _ _ s3 s5 res hsect P0.ok.nodrop
    (fun k e h hn => by
      rcases c0 k e h with h' | h'
      · rw [hn] at h'; cases h'
      · exact h'.2.subset (by simp))
    (fun k e h hn => by
      rw [F.cond] at hn
      rcases c1 k e h with h' | h'
      · rw [hn] at h'; cases h'
      · exact h'.2.subset (by simp))
  subst hres
  have hp5 : pre s5 := hpre.same (by rw [hs5]; rfl) hp3
  -- what the branches hand to the rest of the case
  obtain ⟨bk1, hbk1, hpar1⟩ := P1.th_blk
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt P1.ok (by rw [hbk1]; rfl)
  have ent1 : ∀ x ∈ entries (A 0) nex1.laz whole, sF.g.bo ≤ x.o ∧ x.o < s2.g.bo := fun x hx => by
    obtain ⟨a, b⟩ := P1.ent x hx
    rcases a with a | ⟨e, he, _⟩
    · exact ⟨a, b.lt P1.ok⟩
    · cases he
  have ent0 : ∀ x ∈ entries (A 0) nex0.laz whole, s2.g.bo ≤ x.o ∧ x.o < s3.g.bo := fun x hx => by
    obtain ⟨a, b⟩ := P0.ent x hx
    rcases a with a | ⟨e, he, _⟩
    · exact ⟨a, b.lt P0.ok⟩
    · cases he
  -- the calls that the soft labels of the branches' needs name
  have lab1 : ∀ x ∈ entries (A 0) nex1.laz whole, ∀ p, HoonMap.get s2.sofp x.o = some p → sF.g.bo ≤ p.o :=
    fun x hx p hp => by
      rcases P1.lab_new x hx p hp with h | ⟨e, he, _⟩
      · exact h
      · cases he
  have lab0 : ∀ x ∈ entries (A 0) nex0.laz whole, ∀ p, HoonMap.get s3.sofp x.o = some p → s2.g.bo ≤ p.o :=
    fun x hx p hp => by
      rcases P0.lab_new x hx p hp with h | ⟨e, he, _⟩
      · exact h
      · cases he
  have entAt0 : ∀ o, EntAt s2 o → EntAt s3 o := fun o h => by
    have ho := h.lt P1.ok
    rcases h with ⟨hb, hs⟩ | hl
    · refine Or.inl ⟨?_, by rw [hso0 o ho]; exact hs⟩
      obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨b', hb'', _⟩ := P0.keep o b hb'
      rw [hb'']; rfl
    · exact Or.inr (by rw [hsp0 o ho]; exact hl)
  have reg1 : ∀ x ∈ lazyRegs nex1.laz, (sF.g.re ≤ x ∨ x ∈ flattenNeed sur1.ned) ∧ x < s2.g.re := fun x hx => by
    have := P1.regs x hx
    rwa [lazyRegs_ofSure] at this
  have reg0 : ∀ x ∈ lazyRegs nex0.laz, (s2.g.re ≤ x ∨ x ∈ flattenNeed sur0.ned) ∧ x < s3.g.re := fun x hx => by
    have := P0.regs x hx
    rwa [lazyRegs_ofSure] at this
  -- a tag at an entry of the branches' needs, or at the block of the bond of its call, is inside their region
  have et0 : ∀ x ∈ entries (A 0) nex0.laz whole, ∀ t, (HoonMap.get s3.g.tags x.o = some t ∨
      ∃ p, HoonMap.get s3.sofp x.o = some p ∧ HoonMap.get s3.g.tags p.o = some t) → (rid :: region) <:+ t :=
    fun x hx t h => by
      rcases P0.ent_tag x hx t h with h | ⟨q, hq, _⟩
      · exact h
      · cases hq
  have et1 : ∀ x ∈ entries (A 0) nex1.laz whole, ∀ t, (HoonMap.get s2.g.tags x.o = some t ∨
      ∃ p, HoonMap.get s2.sofp x.o = some p ∧ HoonMap.get s2.g.tags p.o = some t) → (rid :: region) <:+ t :=
    fun x hx t h => by
      rcases P1.ent_tag x hx t h with h | ⟨q, hq, _⟩
      · exact h
      · cases hq
  have B : Branches s0 s3 nex0 nex1 :=
    { owns := ((Owns.sameF F.soft (BFr.of_lt hok0 F.frame) F.sofp).trans P1.own.old (by omega)).trans P0.own.old (by omega)
      w0 := P0.own.g.ent
      w1 := fun q hq => P0.own.old.1 _ (ent1 q hq).2 (P1.own.g.ent q hq)
      ns0 := P0.th_soft
      ns1 := P0.soft_keys _ ht1 P1.th_soft
      ok := P0.ok
      bo_le := by omega
      re_le := by omega
      keep := fun o h => by
        have := unpM_lt hok0 h
        rw [hno0 o (by omega) (by omega), hno1 o (by omega) (by omega), F.frame o this]; exact h
      a0 := P0.th_args
      a1 := P1.th_args
      b0 := P0.th_blk
      b1 := ⟨bk1, by rw [hno0 _ ht1 (by omega)]; exact hbk1, hpar1⟩
      e0 := fun x hx => ⟨by have := ent0 x hx; omega, (P0.ent x hx).2⟩
      e1 := fun x hx => ⟨by have := ent1 x hx; omega, entAt0 _ (P1.ent x hx).2⟩
      sofp_old := fun l hl => by rw [hsp0 l (by omega), hsp1 l (by omega), F.sofp]
      labs := ⟨s2.g.bo, by omega, fun x hx p hp => by
          rw [hsp0 _ (ent1 x hx).2] at hp
          exact ⟨by have := lab1 x hx p hp; omega, P1.ok.lab_lt hp⟩,
        fun x hx p hp => lab0 x hx p hp⟩
      x01 := fun x hx => by
        have := ent1 x hx
        rcases P0.th_new with h | h
        · omega
        · rw [h]; show x.o ≠ s0.g.bo; omega
      x10 := fun x hx => by have := ent0 x hx; omega
      xe := fun x hx e he => by have := ent0 x hx; have := ent1 e he; omega
      r0 := fun x hx => by
        obtain ⟨a, b⟩ := reg0 x hx
        rcases a with a | a
        · omega
        · have := (F.fresh x (Or.inl a)).1; omega
      r1 := fun x hx => by
        obtain ⟨a, b⟩ := reg1 x hx
        rcases a with a | a
        · omega
        · have := (F.fresh x (Or.inr a)).1; omega
      nd0 := P0.nodup
      nd1 := P1.nodup
      apart := fun x hx hx' => by
        obtain ⟨a, _⟩ := reg0 x hx
        obtain ⟨a', b'⟩ := reg1 x hx'
        rcases a with a | a
        · omega
        · rcases a' with a' | a'
          · have := (F.fresh x (Or.inl a)).2; omega
          · exact F.apart x a a'
      o0 := P0.once
      o1 := fun x hx => by
        obtain ⟨a, b⟩ := reg1 x hx
        exact P0.defs x b (fun hy => by
          rw [lazyRegs_ofSure] at hy
          rcases a with a | a
          · have := (F.fresh x (Or.inl hy)).2; omega
          · exact F.apart x hy a) (P1.once x hx)
      nc0 := P0.ncond
      nc1 := fun x hx => by
        cases e : HoonMap.get s3.g.cond x with
        | none => rfl
        | some v =>
          rcases c0 x v e with h | h
          · rw [P1.ncond x hx] at h; cases h
          · have := (reg1 x hx).2; omega
      t0 := ⟨P0.keys, P0.norm⟩
      t1 := ⟨P1.keys, P1.norm⟩
      nb0 := P0.normB
      nb1 := P1.normB
      l0 := P0.lax
      l1 := P1.lax
      c0 := P0.celG
      c1 := P1.celG.keep P0.celKeep P0.parKeep ht1 (fun q hq => (ent1 q hq).2)
      celK := F.celKeep.trans (P1.celKeep.trans P0.celKeep P1.bo_le) (by omega)
      parK := F.parKeep.trans (P1.parKeep.trans P0.parKeep P1.bo_le) (by omega) }
  have g1' : Ents E s3 nex1.laz := fun x hx =>
    hE.mono s2 s3 x (g1 x hx) (hsp0 _ (ent1 x hx).2) (fun p hp => hso0 _ (P1.ok.lab_lt hp))
  obtain ⟨hp7, T, g7, ET⟩ := six_tail (gul := gul) (mine := Rets.one) env code hpre hE rp p q r hp (CGoalL.next laz th) region (rid :: region)
    hok0 B g0 g1' hs5 hp5 hc nex s7 hlast (List.suffix_cons _ _)
  have hle7 := T.bo_le
  have hre7 := T.re_le
  have hsuf : ∀ {l : List Nat}, (rid :: region) <:+ l → region <:+ l := fun h =>
    (List.suffix_cons rid region).trans h
  have fr : ∀ o, o < s0.g.bo → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s0.g) o := fun o ho => by
    rw [T.frame o (by omega) (fun q hq => by have := ent0 q hq; omega) (fun q hq => by have := ent1 q hq; omega),
      hno0 o (by omega) (by omega), hno1 o (by omega) (by omega), F.frame o ho]
  have so : ∀ o, o < s0.g.bo → HoonMap.get s7.soft o = HoonMap.get s0.soft o := fun o ho => by
    rw [T.soft_old o (by omega), hso0 o (by omega), hso1 o (by omega), F.soft]
  have sp : ∀ l, l < s0.g.bo → HoonMap.get s7.sofp l = HoonMap.get s0.sofp l := fun l hl => by
    rw [T.sofp_old l (by omega), hsp0 l (by omega), hsp1 l (by omega), F.sofp]
  have cd : ∀ k, k < s0.g.re → HoonMap.get s7.g.cond k = HoonMap.get s0.g.cond k := fun k hk => by
    rw [T.cond_old k (by omega), P0.cond_old k (by omega), P1.cond_old k (by omega), F.cond]
  refine ⟨hp7, ⟨⟨⟨T.ok, by omega, by omega, fun o ho _ _ _ => fr o ho, fun o ho h => by rw [so o ho]; exact h,
    fun o ho _ => so o ho, fun l hl _ => sp l hl, cd, ?keep, ?front, T.th_args,
    Or.inl (by have := T.th_new; omega), T.th_blk, ?ent, ?entReg, T.th_soft, ?regs, T.nodup, T.ncond, ?cond, ?tags, ?enttag,
    ?blk, T.lax, T.norm, T.normB, T.keys, ?lab, ReqOld.of_eq so, fun h => absurd h (by have := T.th_new; omega),
    (((show Defs s0 sF (fun x => x ∈ lazyRegs laz) from fun x _ hn hd =>
          F.nodef (fun y hy => hG.ncond y (mem_lazyRegs.2 (Or.inl hy))) hd
            (fun hy => hn (mem_lazyRegs.2 (Or.inl hy)))).trans P1.defs (by omega) (fun x hx h => by
        rw [lazyRegs_ofSure] at h
        have := (F.fresh x (Or.inr h)).1; omega)).trans P0.defs (by omega) (fun x hx h => by
        rw [lazyRegs_ofSure] at h
        have := (F.fresh x (Or.inl h)).1; omega)).trans T.defs (by omega) (fun x hx h => by
        rcases h with h | h
        · rcases (reg0 x h).1 with a | a
          · omega
          · have := (F.fresh x (Or.inl a)).1; omega
        · rcases (reg1 x h).1 with a | a
          · omega
          · have := (F.fresh x (Or.inr a)).1; omega),
    T.once, OwnP.transNew B.owns T.own B.bo_le T.th_new, fun _ hT _ _ => ?vw⟩,
    ((F.jmps.trans P1.jumps (by omega) (fun t ht h => by
        have h' : t = s0.g.bo + 1 := h
        omega)).trans P0.jumps (by omega) (fun t ht h => by
        have h' : t = s0.g.bo := h
        omega)).trans T.jumps (by omega) (fun t ht h => by
        rcases h with h | h <;> omega), fun _ => T.th_nojmp,
    fun _ => ((((F.ej hok0).trans (P1.edges F.ok.elt) (by omega) (fun t h => Or.inr ⟨by
          have h' : t = s0.g.bo + 1 := h
          omega, by
          have h' : t = s0.g.bo + 1 := h
          rw [h']; exact (F.noJmp1 hok0 hth0).noEdge⟩)).trans (P0.edges P1.ok.elt) (by omega) (fun t h => Or.inr ⟨by
          have h' : t = s0.g.bo := h
          omega, by
          have h' : t = s0.g.bo := h
          rw [h']; exact hNJ.noEdge⟩)).trans T.edges (by omega) (fun t h => by
        rcases h with h | h
        · refine Or.inr ⟨by rcases P0.th_new with a | a <;> omega, ?_⟩
          rw [h]
          refine (P0.th_nojmp ?_).noEdge
          rcases P0.th_new with a | a
          · exact NoJmp.of_ge P1.ok a
          · have a' : nex0.th.there = s0.g.bo := a
            rw [a']; exact hNJ
        · refine Or.inr ⟨by omega, ?_⟩
          rw [h]
          refine (P0.jumps _ ht1 (fun hp => by
            have hp' : nex1.th.there = s0.g.bo := hp
            omega) (P1.th_nojmp ?_)).noEdge
          rcases P1.th_new with a | a
          · exact NoJmp.of_ge F.ok a
          · have a' : nex1.th.there = s0.g.bo + 1 := a
            rw [a']; exact F.noJmp1 hok0 hth0)),
    fun hs => by
      have hF := F.bo
      have bF1 : BornP s0.g.bo s2 nex1.th.there :=
        BornP.seqE F.ok.epiLt (by omega) (BornP.same hs F.soft (s0.g.bo + 1)) (P1.born F.ok.softTop) P1.recFr
          (P1.edges F.ok.elt) P1.th_new (fun a => P1.th_nojmp (NoJmp.of_ge F.ok a))
      have bF0 : BornP s0.g.bo s2 s0.g.bo :=
        BornP.keep F.ok.epiLt (by omega) (BornP.same hs F.soft s0.g.bo) (P1.born F.ok.softTop) P1.recFr
          (P1.edges F.ok.elt).pfr (by omega)
      exact T.born s0.g.bo (by have := P1.bo_le; have := P0.bo_le; omega)
        (BornP.seqE P1.ok.epiLt (by have := P1.bo_le; omega) bF0 (P0.born P1.ok.softTop) P0.recFr
          (P0.edges P1.ok.elt) P0.th_new (fun a => P0.th_nojmp (NoJmp.of_ge P1.ok a)))
        (BornP.keep P1.ok.epiLt (by have := P1.bo_le; omega) bF1 (P0.born P1.ok.softTop) P0.recFr
          (P0.edges P1.ok.elt).pfr ht1), ?chain, fun h => T.shape (P0.shape (P1.shape (F.shape hok0.toLab h (lazyRegs_nodup_sure hG.nodup) (unpM_lt hok0 (by obtain ⟨b, hb, _⟩ := hG.th_blk; rw [hb]; rfl)) (par_nil_of_unp hG.th_blk) (fun y hy => hG.ncond y (mem_lazyRegs.2 (Or.inl hy))) hG.cel.thC (DefFresh.of_noDef fun r hr => ⟨hG.once r (mem_lazyRegs.2 (Or.inl hr)), hG.ncond r (mem_lazyRegs.2 (Or.inl hr))⟩)))),
        B.celK.trans T.celKeep B.bo_le, B.parK.trans T.parKeep B.bo_le, T.celG⟩, ?fam, ?names⟩, ?run, g7, by have := T.th_new; omega⟩
  case vw =>
    -- the three view clauses: `+fork-sure`, the two branches toward the copies, the rest
    -- of the case (`Total.VwFork.next`); the entries of the goal's need name no register (`hnone`)
    refine Total.VwN.unsure (noneEq_noFill (laz := (⟨Sure.bunt, laz.ents⟩ : Lazy LS)) hnone) ?_
    exact Total.VwFork.next hok0 (F.forkSure hok0 hG) P1.ok P0.ok (P1.vw trivial hT F.ok G1)
      (P0.vw trivial hT P1.ok G0) (T.vw hT) (fun x hx => (F.fresh x hx).2) F.apart P1.bo_le P1.re_le
      P0.bo_le P0.re_le hno1 hso1 hsp1 P1.cond_old hno0 hso0 hsp0 P0.cond_old
      (fun e he => ent1 _ (List.mem_map.2 ⟨e, he, rfl⟩))
      (fun e he p hp => lab1 _ (List.mem_map.2 ⟨e, he, rfl⟩) p hp)
      (fun e he => (ent0 _ (List.mem_map.2 ⟨e, he, rfl⟩)).1)
      (fun e he p hp => lab0 _ (List.mem_map.2 ⟨e, he, rfl⟩) p hp)
      reg1 (fun r hr => (reg0 r hr).1) (F.noJmp1 hok0 hth0).blk hNJ.blk ht1 ht1n
      (fun _ => Total.SrcNS.of_noJmp (F.noJmp1 hok0 hth0).blk G1.th_soft _)
      (fun _ => Total.SrcNS.of_noJmp hNJ.blk G0.th_soft _)
  case chain =>
    -- (CHAIN): `+fork-sure` opens no call; the branches toward the copies, which are new blocks; the tail
    intro hs
    have hF := F.bo
    have ow0 : Own sF s0.g.bo := (Own.of_ge hok0 (Nat.le_refl _)).same F.soft
    have ow1 : Own sF (s0.g.bo + 1) := (Own.of_ge hok0 (Nat.le_succ _)).same F.soft
    have ow0' : Own s2 s0.g.bo := P1.own.old.1 _ (show s0.g.bo < sF.g.bo by omega) ow0
    have c1 : ChainN s0.g.bo s2 :=
      P1.chainAfter F.ok (by omega) (ChainN.ofSame hs F.soft) (fun _ _ => ow1.lp)
    have c2 : ChainN s0.g.bo s3 :=
      P0.chainAfter P1.ok (by have := P1.bo_le; omega) c1 (fun _ _ => ow0'.lp)
    refine T.chain s0.g.bo (by have := P1.bo_le; have := P0.bo_le; omega) c2 (fun _ _ => ?_) (fun _ _ => ?_)
    · rcases P0.th_new with a | a
      · exact (P0.own.th a).lp
      · have a' : nex0.th.there = s0.g.bo := a
        rw [a']
        exact (P0.own.old.1 _ (by have := P1.bo_le; omega) ow0').lp
    · rcases P1.th_new with a | a
      · exact (P0.own.old.1 _ ht1 (P1.own.th a)).lp
      · have a' : nex1.th.there = s0.g.bo + 1 := a
        rw [a']
        exact (P0.own.old.1 _ (by have := P1.bo_le; omega)
          (P1.own.old.1 _ (show s0.g.bo + 1 < sF.g.bo by omega) ow1)).lp
  case names =>
    -- the pass of (NAMES): `+fork-sure`, the branches toward the copies, the tail
    have nF := F.names hok0 (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)
    refine (((nF.trans (P1.names) hreF (by omega) (fun x hx h => ?_) (fun ep hep h => ?_)).trans
      (P0.names) (by omega) (by omega) (fun x hx h => ?_) (fun ep hep h => ?_)).trans
      (T.names) (by omega) (by omega) (fun x hx h => ?_) (fun ep hep h => ?_))
    · rw [lazyRegs_ofSure] at h
      have := (F.fresh x (Or.inr h)).1; omega
    · obtain ⟨q, hq, _⟩ := h; cases hq
    · rw [lazyRegs_ofSure] at h
      have := (F.fresh x (Or.inl h)).1; omega
    · obtain ⟨q, hq, _⟩ := h; cases hq
    · rcases h with h | h
      · rcases (reg0 x h).1 with h' | h'
        · omega
        · have := (F.fresh x (Or.inl h')).1; omega
      · rcases (reg1 x h).1 with h' | h'
        · omega
        · have := (F.fresh x (Or.inr h')).1; omega
    · obtain ⟨q, hq, e⟩ := h
      rcases hq with hq | hq
      · have := ent0 q hq; omega
      · have := ent1 q hq; omega
  case fam =>
    -- the pass of (HOME): `+fork-sure`, the branches toward the copies, the first need in flight, the tail
    rintro ⟨hH, hGF, _⟩
    obtain ⟨hHF, fF, kF⟩ := F.fam hok0 hH (fun y hy => hGF y (Or.inl hy))
    have n1 : ∀ x ∈ flattenNeed sur1.ned, NoFam sF x := fun x hx =>
      kF.noFam (NoFam.of_ge hok0 (F.fresh x (Or.inr hx)).1)
    have n0 : ∀ x ∈ flattenNeed sur0.ned, NoFam sF x := fun x hx =>
      kF.noFam (NoFam.of_ge hok0 (F.fresh x (Or.inl hx)).1)
    obtain ⟨gA, fA⟩ := P1.fam (FamG.ofSureFree hHF n1)
    obtain ⟨gB, fB⟩ := P0.fam (FamG.ofSureFree gA.1 (fun x hx =>
      fA.noFam (n0 x hx) (F.fresh x (Or.inl hx)).2))
    have gA3 : FamG s3 nex1.laz := FamG.fly fB gB.1 gA.2 (fun x hx => (reg1 x hx).2)
      (fun e he => hsp0 _ (ent1 _ (List.mem_map.2 ⟨e, he, rfl⟩)).2)
    obtain ⟨g7', f7⟩ := T.fam gB.1 gB.2 gA3.2
    exact ⟨g7', ((fF.trans fA hreF).trans fB (by have := P1.re_le; omega)).trans f7
      (by have := P1.re_le; have := P0.re_le; omega)⟩
  case lab =>
    intro x hx p hp
    refine Or.inl ?_
    rcases T.lab_new x hx p hp with h | ⟨e, he | he, heo⟩
    · omega
    · rw [← heo, T.sofp_old _ (ent0 e he).2] at hp
      have := lab0 e he p hp; omega
    · rw [← heo, T.sofp_old _ (by have := ent1 e he; omega), hsp0 _ (ent1 e he).2] at hp
      have := lab1 e he p hp; omega
  case keep =>
    intro o b hb
    exact ⟨b, by rw [fr o (unpM_lt hok0 (by rw [hb]; rfl))]; exact hb, rfl⟩
  case front =>
    intro o b _ hb _
    exact front_of_eq (fr o (unpM_lt hok0 (by rw [hb]; rfl))) hb
  case ent =>
    intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨Or.inl ?_, a⟩
    rcases b with b | ⟨e, he | he, heo⟩
    · omega
    · have := ent0 e he; omega
    · have := ent1 e he; omega
  case entReg =>
    refine EntReg.ofNew _ fun x hx => ?_
    obtain ⟨a, b⟩ := T.ent x hx
    rcases b with b | ⟨e, he | he, heo⟩
    · omega
    · have := ent0 e he; omega
    · have := ent1 e he; omega
  case regs =>
    intro x hx
    obtain ⟨a, b⟩ := T.regs x hx
    refine ⟨Or.inl ?_, a⟩
    rcases b with b | b | b
    · omega
    · exact (B.r0 x b).1
    · exact (B.r1 x b).1
  case cond =>
    intro k e h
    rcases T.cond k e h with h | ⟨hk, h | ⟨q, hq | hq, htag⟩⟩
    · rcases c0 k e h with h | h
      · rcases c1 k e h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, Or.inl (hsuf h.2)⟩
      · exact Or.inr ⟨by omega, Or.inl (hsuf h.2)⟩
    · exact Or.inr ⟨by omega, Or.inl h⟩
    · exact Or.inr ⟨by omega, Or.inl (hsuf (et0 q hq _ (Or.inl htag)))⟩
    · exact Or.inr ⟨by omega, Or.inl (hsuf (et1 q hq _
        (Or.inl (by rw [← P0.tags _ (ent1 q hq).2]; exact htag))))⟩
  case tags =>
    intro o ho
    rw [T.tags o (by omega), P0.tags o (by omega), P1.tags o (by omega), F.tags]
  case enttag =>
    intro x hx t ht
    refine Or.inl ?_
    rcases T.ent_tag x hx t ht with h | ⟨e, he | he, h⟩
    · exact h
    · exact hsuf (et0 e he t h)
    · refine hsuf (et1 e he t ?_)
      have hlt := (ent1 e he).2
      rcases h with h | ⟨p, hp, h⟩
      · exact Or.inl (by rw [← P0.tags _ hlt]; exact h)
      · rw [hsp0 _ hlt] at hp
        exact Or.inr ⟨p, hp, by rw [← P0.tags _ (P1.ok.lab_lt hp)]; exact h⟩
  case blk =>
    intro o ho hb
    exfalso
    rcases T.blk o (by omega) hb with ⟨x, hx, p, hp, h⟩ | ⟨x, hx, p, hp, h⟩
    · obtain ⟨y, hy, _⟩ := P0.blk o (by omega) ⟨x, hx, p, hp, h⟩
      cases hy
    · have hlt := (ent1 x hx).2
      rw [hsp0 _ hlt] at hp
      rw [hso0 _ (P1.ok.lab_lt hp)] at h
      obtain ⟨y, hy, _⟩ := P1.blk o (by omega) ⟨x, hx, p, hp, h⟩
      cases hy
  case run =>
    intro σ w subj rs fuel f hW hN hRA _ hO hF hR hS
    have hW0 : WOld w s0 (rs.map (·.1)) := ⟨hW.store, fun y hy => ⟨(hW.frames y hy).1, fun x hx =>
      ⟨((hW.frames y hy).2 x hx).1, fun l hl => ((hW.frames y hy).2 x hx).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
    obtain ⟨hRh, hRt⟩ := List.pairwise_cons.1 hRA
    have hWf : ∀ y ∈ w.frames, y.o < s0.g.bo := fun y hy => (hW.frames y hy).1
    have hWr : ∀ y ∈ w.frames, ∀ x ∈ flattenNeed y.sur.ned, x < s0.g.re := fun y hy x hx =>
      ((hW.frames y hy).2 x hx).1
    -- the riders in a later state, and apart from a copy
    have needs : ∀ (s : GenSf TM), s0.g.re ≤ s.g.re → s0.g.bo ≤ s.g.bo → NeedsOK s (rs.map (·.1)) :=
      fun s hre hbo l hl =>
        ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun y hy => by have := (hN l hl).2 y hy; omega⟩
    have apartC : ∀ (sur : Sure LS), (∀ x ∈ flattenNeed sur.ned, s0.g.re ≤ x) →
        RidersApart ((ofSure sur, A 0, whole) :: rs) := fun sur hfresh =>
      List.pairwise_cons.2 ⟨fun r hr x hx hx' => by
        rw [lazyRegs_ofSure] at hx
        have := hfresh x hx
        have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x hx'
        omega, hRt⟩
    refine ET w subj rs fuel f hW0 hN hRt hO hF hR hS ?_ ?_
    · -- the yes branch: (RUN) for `q` in the state after the no branch, then the join
      intro n fb _ hSq
      have hFq : Fits (gul := gul) code q subj := hF.six.2.1
      have hRq : ∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true := fun x hx =>
        ridesOn_sub env.cod _ q x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).2.1) (hR x hx)
      have hE1 : ∀ y ∈ entries subj nex1.laz fb, sF.g.bo ≤ y.o ∧ y.o < s2.g.bo := fun y hy => by
        obtain ⟨y', hy', ho, _⟩ := entries_o hy
        rw [← ho]; exact ent1 y' hy'
      have hWq : WOld ({ w with frames := entries subj nex1.laz fb ++ w.frames } : World σ) s2
          (ofSure sur0 :: rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨y', hy', _, hs⟩ := entries_o hy
          refine ⟨(hE1 y hy).2, fun x hx => ?_⟩
          have b := reg1 x (mem_lazyRegs.2 (Or.inr ⟨y', hy', by rw [hs]; exact hx⟩))
          refine ⟨b.2, fun l hl hmem => ?_⟩
          rw [List.mem_cons] at hl
          rcases hl with rfl | hl
          · rw [lazyRegs_ofSure] at hmem
            rcases b.1 with b1 | b1
            · have := (F.fresh x (Or.inl hmem)).2; omega
            · exact F.apart x hmem b1
          · have := (hN l hl).1 x hmem
            rcases b.1 with b1 | b1
            · omega
            · have := (F.fresh x (Or.inr b1)).1; omega
        · obtain ⟨hyo, hyr⟩ := hW.frames y hy
          refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
          rw [List.mem_cons] at hl
          rcases hl with rfl | hl
          · rw [lazyRegs_ofSure] at hmem
            have := (F.fresh x (Or.inl hmem)).1
            have := (hyr x hx).1
            omega
          · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
      obtain ⟨fq, hqE⟩ : ∃ fq, RunSpec.blur (RunNexS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames }
            s3 nex0 subj fb (riders nex0.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero v) => KS (gul := gul) { w with frames := entries subj nex1.laz fb ++ w.frames } s2
                (CGoalL.next (ofSure sur0) (jmp0 s0.g.bo)) v fq rs
            | x => x) :=
        E0 _ subj rs n fb hWq (needs s2 (by omega) (by omega))
          (apartC sur0 (fun x hx => (F.fresh x (Or.inl hx)).1)) (fun y hy => by cases hy) (hO.weaken (by omega) (by omega)) hFq hRq hSq
      rw [hqE]
      cases nommA libT gul ans n w.trace subj q with
      | none => exact ⟨whole, rfl⟩
      | some tq =>
        cases tq with
        | zero v' =>
          obtain ⟨f', J⟩ := RunS_join (gul := gul) hok0 P1.ok
            (fun o ho => by rw [hno1 o (by omega) (by omega), F.frame o ho])
            (fun o ho => by rw [hso1 o (by omega), F.soft])
            (fun k hk => by rw [P1.cond_old k (by omega), F.cond])
            (fun l hl => by rw [hsp1 l (by omega), F.sofp]) s0.g.bo
            (s0.g.bo + 2) sur0 laz th F.lok0 (by rw [hno1 _ (by omega) (by omega)]; exact F.b0)
            (by rw [hno1 _ (by omega) (by omega)]; exact F.bj)
            (by rw [hso1 _ (by omega), F.soft]; exact hok0.soft_none (Nat.le_refl _))
            (by rw [hso1 _ (by omega), F.soft]; exact hok0.soft_none (by omega))
            (Nat.le_refl _) (by omega) (by omega) F.sh0 F.nd0
            (fun x hx => (F.fresh x (Or.inl hx)).1) hG hns hnone w (entries subj nex1.laz fb)
            (fun y hy => by have := hE1 y hy; omega)
            (fun y hy p hp => by
              obtain ⟨y', hy', ho, _⟩ := entries_o hy
              have := lab1 y' hy' p (by rw [ho]; exact hp)
              omega)
            v' fq rs hWf hWr hN hRA
          exact ⟨f', congrArg RunSpec.blur J⟩
        | _ => exact ⟨whole, rfl⟩
    · -- the no branch: the entries of the yes branch are at blocks made after it; (RUN) for `r`, then the join
      intro n fb _ hSr
      have hFr : Fits (gul := gul) code r subj := hF.six.2.2
      have hRr : ∀ x ∈ rs, ridesOn env.cod r x.1 x.2.1 = true := fun x hx =>
        ridesOn_sub env.cod _ r x.1 x.2.1 (fun h => (hinted_six env.cod p q r h).2.2) (hR x hx)
      have tr : RunNexS (gul := gul) { w with frames := entries subj nex0.laz fb ++ w.frames } s3 nex1 subj fb
            (riders nex1.th.there rs) = RunNexS (gul := gul) w s2 nex1 subj fb (riders nex1.th.there rs) :=
        RunS_frameC (gul := gul) (s := s2) (s' := s3) (fun x => x < s2.g.bo ∧ x ≠ s0.g.bo) (fun x hx => hx.1)
          (fun o b ho hb t ht => ⟨unpM_closed P1.ok o b ho.1 hb t ht, fun e => hNJ.opn hb (e ▸ ht)⟩)
          (fun o e ho he hk => ⟨P1.ok.soft.out o e he hk, hNJ.out o e he hk⟩)
          (fun o ho => hno0 o ho.1 ho.2) w
          { w with frames := entries subj nex0.laz fb ++ w.frames } rfl rfl rfl
          rfl _ _
          (fun x hx => HSame.of_old P1.ok (hso0 x hx) P0.cond_old (fun _ _ => by
            show pend s3 ((about subj nex1.th.there nex1.laz fb ++ riders nex1.th.there rs) ++
                (entries subj nex0.laz fb ++ w.frames)) x =
              pend s2 ((about subj nex1.th.there nex1.laz fb ++ riders nex1.th.there rs) ++ w.frames) x
            rw [pend_skip _ _ _ x (atBond_nil (fun y hy p hp => by
              obtain ⟨y', hy', ho, _⟩ := entries_o hy
              have := lab0 y' hy' p (by rw [ho]; exact hp)
              omega))]
            exact pend_congr (fun y hy => by
              refine hsp0 _ ?_
              rcases List.mem_append.1 hy with hy | hy
              · rcases List.mem_append.1 hy with hy | hy
                · rw [about_eq] at hy
                  rcases List.mem_cons.1 hy with rfl | hy
                  · exact ht1
                  · obtain ⟨y', hy', ho, _⟩ := entries_o hy
                    rw [← ho]; exact (ent1 y' hy').2
                · rcases mem_riders hy with h | h
                  · rw [h]; exact ht1
                  · have := hN.ridersE_lt hok0 y h; omega
              · have := hWf y hy; omega) x))
          (fun x hx m => by
          have z1 : (entries subj nex0.laz fb).filter (·.o == x) = [] :=
            filter_o_nil (fun y hy => by
              obtain ⟨y', hy', ho, _⟩ := entries_o hy
              have := ent0 y' hy'; omega)
          simp only [List.filter_append, z1, List.nil_append]) nex1.th ⟨ht1, by omega⟩
      rw [tr]
      have hWr1 : WOld w sF (ofSure sur1 :: rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
        obtain ⟨hyo, hyr⟩ := hW.frames y hy
        refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
        rw [List.mem_cons] at hl
        rcases hl with rfl | hl
        · rw [lazyRegs_ofSure] at hmem
          have := (F.fresh x (Or.inr hmem)).1
          have := (hyr x hx).1
          omega
        · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
      obtain ⟨fr', hrE⟩ : ∃ fr', RunSpec.blur (RunNexS (gul := gul) w s2 nex1 subj fb (riders nex1.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj r with
            | some (Tone.zero v) => KS (gul := gul) w sF (CGoalL.next (ofSure sur1) (jmp0 (s0.g.bo + 1))) v fr' rs
            | x => x) :=
        E1 w subj rs n fb hWr1 (needs sF hreF (by omega)) (apartC sur1 (fun x hx => (F.fresh x (Or.inr hx)).1))
          (fun y hy => by cases hy) (hO.weaken (by omega) (by omega)) hFr hRr hSr
      rw [hrE]
      cases nommA libT gul ans n w.trace subj r with
      | none => exact ⟨whole, rfl⟩
      | some tq =>
        cases tq with
        | zero v' =>
          obtain ⟨f', J⟩ : ∃ f', RunS (gul := gul) w sF (jmp0 (s0.g.bo + 1)) (about v' (s0.g.bo + 1) (ofSure sur1) fr' ++
              riders (s0.g.bo + 1) rs) = RunS (gul := gul) w s0 th (about v' th.there laz f' ++ riders th.there rs) :=
            RunS_join (gul := gul) hok0 F.ok F.frame (fun o _ => by rw [F.soft]) (fun k _ => by rw [F.cond])
              (fun l _ => by rw [F.sofp]) (s0.g.bo + 1) (s0.g.bo + 2) sur1 laz th F.lok1
              F.b1 F.bj (by rw [F.soft]; exact hok0.soft_none (by omega))
              (by rw [F.soft]; exact hok0.soft_none (by omega)) (by omega)
              (by omega) (by omega) F.sh1 F.nd1 (fun x hx => (F.fresh x (Or.inr hx)).1) hG hns hnone w []
              (fun y hy => by cases hy) (fun y hy => by cases hy) v' fr' rs hWf hWr hN hRA
          exact ⟨f', congrArg RunSpec.blur J⟩
        | _ => exact ⟨whole, rfl⟩

/-- **(RUN) for `[%6 p q r]` toward `[%next laz th]` on the path without lazy needs, `mono` `|`**, whatever soft
calls are open, for a goal whose need has no entry at a soft label: `PostN` and `RunEqNA` from (RUN) for `p`,
`q` and `r`, and the `then` handed back is a new block. -/
theorem six_next_simple (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop}
    (hE : EntClass E)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm)
    {mp : Rets} (hp : RunLawGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rp env code p mp)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rq env code q) (hr : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rr env code r) (laz : Lazy LS)
    (th : Jmp)
    (region : List Nat)
    (hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true)
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS rp rq rr laz th region s0 = some (nex, s7)) (hp0 : EnvIf Ev env.need env.mine s0)
    (hok0 : StOK s0) (hG : GoalN s0 laz th) (hns : NoSoftEnt s0 laz)
    (hst : StatPre s0 (CGoalL.next laz th) region) :
    EnvIf Ev env.need env.mine s7 ∧ PostN s0 s7 laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th s0 s7 nex ∧
      Ents E s7 nex.laz ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, nexCond, s6, st, hb⟩ :=
    sixN_steps rp rq rr laz th region s0 s7 nex h
  exact six_next_main (gul := gul) env code PreOK.envIf hE rp rq rr p q r hp hq hr laz th region hnone st nex s7
    ((copyLS_noSofp _ _).toLift hb) hp0 hok0 hG hns hst

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem six_next_simple_H (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop}
    (hE : EntClass E)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawGA ans gul (Ents E) SoftNone (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNGA ans gul (Ents E) SoftNone (fun g rg => liftS (rr g rg)) env code r) (laz : Lazy LS) (th : Jmp)
    (region : List Nat)
    (hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true)
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextSimpleC rp rq rr laz th region) s0 = some (nex, s7)) (hp0 : SoftNone s0)
    (hok0 : StOK s0) (hG : GoalN s0 laz th) (hst : StatPre s0 (CGoalL.next laz th) region) :
    SoftNone s7 ∧ PostN s0 s7 laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th s0 s7 nex ∧
      Ents E s7 nex.laz ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, nexCond, s6, st, hb⟩ :=
    sixN_steps_H rp rq rr laz th region s0 s7 nex h
  exact six_next_main (gul := gul) env code PreOK.none hE _ _ _ p q r hp hq hr laz th region hnone st nex s7 hb hp0 hok0 hG
    (NoSoftEnt.of_none hok0 hp0 laz) hst

end Formalization.SkaModel.RunSpec
