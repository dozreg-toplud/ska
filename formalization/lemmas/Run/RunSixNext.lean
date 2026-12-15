import lemmas.Run.RunSix

/-! # (RUN) for `[%6 p q r]` toward a goal with a need: the path without lazy needs (track RN1, 2026-12-10)

The case `[%6 p q r]` of `$` of `+run` under `[%next laz then]`, where `+leap` and `+kerf` are not taken and the
forks and bonds of `laz` are `+none-equivalent` (Hoon lines 4241 to 4285, the model `sixNextSimpleCS` at `mono`
`|` and `sixNextSimpleC` at `mono` `&`).  `+fork-sure` gives the sure part of `laz` two copies at the blocks
`o-0` and `o-1`, which join at `barg`; the branches run toward the copies in the region `[id region]`; `+sect`
makes the blocks `yes` and `nuh`; the test runs toward `[%pick yes nuh]`; `+copy`.

1. `sect_plain`: `+sect` (line 5792) where every proxy the branches made has the id of their region in its tag:
   it threads nothing, and the state after it is `sixMid` of `RunSix.lean`.
2. `Run_join`: the law of `+fork-sure` for `Run`.  The run from the block of a copy under the request of the copy
   is the run from the target of the need under the requests of the need.
3. `StOK_grow`, `Forked`, `ForkSteps.eval`: the state after `+fork-sure`.
4. `SixNSteps`, `sixN_steps`, `sixN_steps_H`: the steps of the model, read once for each `mono`.
5. `six_next_main`: `PostN` and `RunEqN` of the `%6` from (RUN) for `p` (toward `%pick`), `q` and `r` (toward a
   goal with a need), by `six_tail` of `RunSix.lean`, given the static part of the state at each call
   (`StatPre`; `six_next_simple`, `six_next_simple_H` of `RunSixS.lean` supply it from the static law of the
   three runs).  `six_next_simple_soft`, `six_next_simple_soft_H`: the path closes no soft call, on the two
   models, both branches of the size test of line 4280.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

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
        simp only [hin, if_true]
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
        · rw [if_pos ht] at h; cases h
        rw [if_neg ht] at h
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
    res = (mk Sure.bunt [((s.g.bo, nex0.laz), (s.g.bo + 1, nex1.laz))] [], s.g.bo, s.g.bo + 1) ∧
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
  rw [if_neg (by rw [show (sixMid s nex0.th nex1.th (rid :: region)).g.drop = s.g.drop from rfl, hd]; simp)] at h
  rw [liftS_bind] at h
  obtain ⟨u6, sf, e6, h⟩ := bind_some h
  obtain ⟨gf, e6', rfl⟩ := liftS_some e6
  have hgf := sectThread_plain rid o0e o1e cB cW _ gf e6' h0 h1
  subst hgf
  by_cases ha0 : nex0.th.args ≠ []
  · rw [if_pos ha0] at h; simp [liftS] at h
  rw [if_neg ha0] at h
  by_cases ha1 : nex1.th.args ≠ []
  · rw [if_pos ha1] at h; simp [liftS] at h
  rw [if_neg ha1] at h
  have h' : some ((mk Sure.bunt [((s.g.bo, nex0.laz), (s.g.bo + 1, nex1.laz))] [], s.g.bo, s.g.bo + 1),
      sixMid s nex0.th nex1.th (rid :: region)) = some (res, s') := h
  cases h'
  exact ⟨Classical.not_not.1 ha0, Classical.not_not.1 ha1, rfl, rfl⟩

/-! ## 2. The law of `+fork-sure` for `Run` -/

/-- Requests honoured after two fills related below `N`. -/
theorem FRel.bind_fills {N : Nat} (l : List Req) {x y : Option Regs} (h : FRel N x y) :
    FRel N (x.bind (RunSpec.fills · l)) (y.bind (RunSpec.fills · l)) := by
  cases x <;> cases y <;> first | trivial | exact h.elim | exact FRel.fills l h

/-- **The run from the block of a copy is the run from the target of the need.**  The state `s'` has the open
code of `s` below `bo-gen` of `s`, the block `o0` that hops with the registers of the copy `sur0` to the join
`barg`, and the join, whose parameters are the registers of the sure part of `laz` and which hops to the target
of `laz`.  The requests `X`, at blocks of `s`, do at every block what the requests of the entries of `laz` do, up
to registers from `re-gen` of `s` on.  Then the run of `s'` from `o0` under the request of the copy, `X` and the
riders is the run of `s` from the target under the requests of `laz` and the riders; other frames `E` at blocks
made since `s` change nothing. -/
theorem Run_joinX {s s' : GenSf TM} (hsf : softFree s = true) (hsf' : softFree s' = true) (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o0 barg : Nat) (sur0 : Sure LS) (laz : Lazy LS) (th : Jmp) (hlok : sur0.lok = laz.sure.lok)
    (ho0 : HoonMap.get (unpM s'.g) o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, barg⟩⟩)
    (hbarg : HoonMap.get (unpM s'.g) barg = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩)
    (hlo : s.g.bo ≤ o0) (hlb : s.g.bo ≤ barg) (hne : o0 ≠ barg)
    (hs : Shape sur0.ned laz.sure.ned) (hnd0 : (flattenNeed sur0.ned).Nodup)
    (h0 : ∀ x ∈ flattenNeed sur0.ned, s.g.re ≤ x)
    (hG : GoalN s laz th)
    (w : World σ) (E : List Req) (hE : ∀ q ∈ E, s.g.bo ≤ q.o ∧ q.o ≠ o0 ∧ q.o ≠ barg)
    (v : Noun) (rs : List (Lazy LS × Noun))
    (X : List Req) (hXo : ∀ q ∈ X, q.o < s.g.bo)
    (hX : ∀ x, x < s.g.bo → ∀ a a', Agree s.g.re a a' →
      FRel s.g.re (fills a ((entries v laz).filter (·.o == x))) (fills a' (X.filter (·.o == x))))
    (hWf : ∀ q ∈ w.frames, q.o < s.g.bo) (hN : NeedsOK s (rs.map (·.1)))
    (hRA : RidersApart ((laz, A 0) :: rs)) :
    Run { w with frames := E ++ w.frames } s' (jmp0 o0) ((about v o0 (ofSure sur0) ++ X) ++ riders o0 rs) =
      Run w s th (about v th.there laz ++ riders th.there rs) := by
  obtain ⟨n0, lok0⟩ := sur0
  simp only at hlok
  subst hlok
  cases th with
  | mk targs tt =>
  have hta : targs = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  obtain ⟨rank, hrank⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have htlt : tt < s.g.bo := htl.1
  obtain ⟨hRh, hRt⟩ := List.pairwise_cons.1 hRA
  have hEr := hN.ridersE_lt hok
  have hned : ∀ x ∈ flattenNeed laz.sure.ned, x < s.g.re := fun x hx => hG.regs x (mem_lazyRegs.2 (Or.inl hx))
  -- the requests at each block
  have L0 : (((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) ++ X) ++ riders o0 rs) ++ (E ++ w.frames)).filter
      (·.o == o0) = ⟨o0, ⟨n0, laz.sure.lok⟩, v⟩ :: ridersS o0 rs := by
    have z1 : E.filter (·.o == o0) = [] := filter_o_nil (fun q hq => (hE q hq).2.1)
    have z2 : w.frames.filter (·.o == o0) = [] := filter_o_nil (fun q hq => by have := hWf q hq; omega)
    have z3 : (riders o0 rs).filter (·.o == o0) = ridersS o0 rs :=
      riders_at_self o0 rs (fun q hq => by have := hEr q hq; omega)
    have z4 : X.filter (·.o == o0) = [] := filter_o_nil (fun q hq => by have := hXo q hq; omega)
    rw [about_eq, entries_ofSure]
    simp [List.filter_append, z1, z2, z3, z4, ofSure, Lazy.sure]
  have Lx : ∀ x, x < s.g.bo →
      (((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) ++ X) ++ riders o0 rs) ++ (E ++ w.frames)).filter (·.o == x) =
        X.filter (·.o == x) ++ ((ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x hx
    have hxo : x ≠ o0 := by omega
    have z1 : E.filter (·.o == x) = [] := filter_o_nil (fun q hq => by have := (hE q hq).1; omega)
    rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, List.cons_append,
      filter_cons_ne (Ne.symm hxo), List.nil_append, List.filter_append, List.filter_append, List.filter_append,
      riders_at_other _ _ rs hxo, z1, List.nil_append, List.append_assoc]
  have Lb : (((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) ++ X) ++ riders o0 rs) ++ (E ++ w.frames)).filter
      (·.o == barg) = [] := by
    have z1 : E.filter (·.o == barg) = [] := filter_o_nil (fun q hq => (hE q hq).2.2)
    have z2 : w.frames.filter (·.o == barg) = [] := filter_o_nil (fun q hq => by have := hWf q hq; omega)
    have z3 : (ridersE rs).filter (·.o == barg) = [] := filter_o_nil (fun q hq => by have := hEr q hq; omega)
    have z4 : X.filter (·.o == barg) = [] := filter_o_nil (fun q hq => by have := hXo q hq; omega)
    rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, List.cons_append, filter_cons_ne hne,
      List.nil_append, List.filter_append, List.filter_append, List.filter_append,
      riders_at_other _ _ rs (Ne.symm hne), z1, z2, z3, z4]
    rfl
  have Rx : ∀ x, x ≠ tt → ((about v tt laz ++ riders tt rs) ++ w.frames).filter (·.o == x) =
      (entries v laz).filter (·.o == x) ++ ((ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x hx
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
      List.filter_append, riders_at_other _ _ rs hx, List.append_assoc]
  have Rt : ((about v tt laz ++ riders tt rs) ++ w.frames).filter (·.o == tt) =
      ⟨tt, laz.sure, v⟩ :: ((entries v laz).filter (·.o == tt) ++
        ((riders tt rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt))) := by
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨tt, laz.sure, v⟩ : Req),
      List.filter_append, List.filter_append, List.append_assoc]
  -- at the target: the request of the need and the sure parts of the riders, then the entries and the rest
  have hkey : fills w.store (((about v tt laz ++ riders tt rs) ++ w.frames).filter (·.o == tt)) =
      (fills w.store (⟨tt, laz.sure, v⟩ :: ridersS o0 rs)).bind
        (fun a => fills a ((entries v laz).filter (·.o == tt) ++
          ((ridersE rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt)))) := by
    rw [Rt, fills_cons, fills_cons, Option.bind_assoc]
    congr 1; funext m1
    have hap : ∀ q ∈ (entries v laz).filter (·.o == tt), ∀ e ∈ ridersS o0 rs, ∀ r ∈ flattenNeed q.sur.ned,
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
  rw [Run_softFree _ _ _ _ hsf', Run_softFree _ _ _ _ hsf]
  congr 1
  show runFrom w.O (unpM s'.g) (((about v o0 (ofSure ⟨n0, laz.sure.lok⟩) ++ X) ++ riders o0 rs) ++ (E ++ w.frames))
      (A 0) w.st w.store w.trace ⟨[], o0⟩ =
    runFrom w.O (unpM s.g) ((about v tt laz ++ riders tt rs) ++ w.frames) (A 0) w.st w.store w.trace ⟨[], tt⟩
  refine runFrom_join (N := s.g.re) (fun x => x < s.g.bo ∧ rank x < rank tt) o0 barg tt n0 laz.sure.ned bt ho0
    hbarg Lb hbt hpar (by rw [hfr tt htlt]; exact hbt) (unpM_regs hok hbt) hsucc (fun x hx => hfr x hx.1) hreg
    ?hrq w.st w.store w.trace ?h
  case hrq =>
    intro x hx a a' hA
    have hxt : x ≠ tt := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
    rw [Lx x hx.1, Rx x hxt, fills_append, fills_append]
    exact FRel.bind_fills _ (hX x hx.1 a a' hA)
  case h =>
    rw [L0, hkey, Lx tt htlt]
    rcases join_entry (N := s.g.re) hs laz.sure.lok v o0 tt (ridersS o0 rs) w.store hnd0 h0 hned hRS with
      ⟨a, b⟩ | ⟨a1, m1, m2, ea, eb, ep, hA⟩
    · have a' : fills w.store (⟨tt, laz.sure, v⟩ :: ridersS o0 rs) = none := a
      exact Or.inl ⟨b, by rw [a']; rfl⟩
    · have ea' : fills w.store (⟨tt, laz.sure, v⟩ :: ridersS o0 rs) = some a1 := ea
      refine Or.inr ⟨m1, m2, eb, ep, ?_⟩
      rw [ea']
      show FRel s.g.re (fills a1 _) _
      rw [fills_append, fills_append]
      exact FRel.bind_fills _ (hX tt htlt a1 m2 hA)

/-- **The same for a need whose forks and bonds are `+none-equivalent`**: their requests do nothing, so no
request stands for them. -/
theorem Run_join {s s' : GenSf TM} (hsf : softFree s = true) (hsf' : softFree s' = true) (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o0 barg : Nat) (sur0 : Sure LS) (laz : Lazy LS) (th : Jmp) (hlok : sur0.lok = laz.sure.lok)
    (ho0 : HoonMap.get (unpM s'.g) o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, barg⟩⟩)
    (hbarg : HoonMap.get (unpM s'.g) barg = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩)
    (hlo : s.g.bo ≤ o0) (hlb : s.g.bo ≤ barg) (hne : o0 ≠ barg)
    (hs : Shape sur0.ned laz.sure.ned) (hnd0 : (flattenNeed sur0.ned).Nodup)
    (h0 : ∀ x ∈ flattenNeed sur0.ned, s.g.re ≤ x)
    (hG : GoalN s laz th) (hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true)
    (w : World σ) (E : List Req) (hE : ∀ q ∈ E, s.g.bo ≤ q.o ∧ q.o ≠ o0 ∧ q.o ≠ barg)
    (v : Noun) (rs : List (Lazy LS × Noun))
    (hWf : ∀ q ∈ w.frames, q.o < s.g.bo) (hN : NeedsOK s (rs.map (·.1)))
    (hRA : RidersApart ((laz, A 0) :: rs)) :
    Run { w with frames := E ++ w.frames } s' (jmp0 o0) (about v o0 (ofSure sur0) ++ riders o0 rs) =
      Run w s th (about v th.there laz ++ riders th.there rs) := by
  have hnoop : ∀ q ∈ entries v laz, ∀ m, fillReq m q = some m := fun q hq m =>
    noneEq_noop v 0 (mk Sure.bunt laz.fork laz.bond) hnone q (by
      show q ∈ _ :: (aboutForks v laz.fork ++ aboutBonds v laz.bond)
      exact List.mem_cons_of_mem _ hq) m
  have J := Run_joinX hsf hsf' hok hfr o0 barg sur0 laz th hlok ho0 hbarg hlo hlb hne hs hnd0 h0 hG w E hE v rs []
    (fun q hq => by cases hq) (fun x _ a a' hA => by
      have e : fills a ((entries v laz).filter (·.o == x)) = some a := by
        have := fills_noop ((entries v laz).filter (·.o == x)) [] a
          (fun q hq => hnoop q (List.mem_filter.1 hq).1)
        rw [List.append_nil] at this
        exact this
      rw [e]
      exact hA) hWf hN hRA
  rw [List.append_nil] at J
  exact J

/-! ## 3. The state after `+fork-sure` -/

/-- `StOK` of a state that has the blocks of `s` and new blocks at new labels, which jump to blocks of `s` or
down a rank `rk` among themselves, and the proxies of `s`. -/
theorem StOK_grow {s s' : GenSf TM} (h : StOK s) (hd : s'.g.drop = false) (hbo : s.g.bo ≤ s'.g.bo)
    (hre : s.g.re ≤ s'.g.re) (hc : s'.g.cond = s.g.cond) (rk : Nat → Nat)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b → HoonMap.get s.g.blocks o = some b ∨
      ((s.g.bo ≤ o ∧ o < s'.g.bo) ∧ (∀ t ∈ finTargets b.fin, t < s.g.bo ∨ (t < s'.g.bo ∧ rk t < rk o)) ∧
        (∀ x ∈ b.par ++ Opt.blockDefs b, x < s'.g.re) ∧
        ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s'.g.re)) : StOK s' := by
  obtain ⟨rank, hrank⟩ := h.acyc
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, t < s.g.bo → rank t ≤ M :=
    ⟨_, fun t ht => le_sum_map rank (List.range s.g.bo) t (List.mem_range.2 ht)⟩
  refine ⟨hd, ?_, ⟨fun x => if x < s.g.bo then rank x else M + 1 + rk x, ?_⟩, ?_, ?_, ?_⟩
  · intro o b hg
    rcases hb o b hg with h1 | ⟨h1, h2, _, _⟩
    · have := h.lab o b h1
      exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
    · exact ⟨h1.2, fun t ht => by rcases h2 t ht with h | h <;> omega⟩
  · intro o b hg t ht
    rcases hb o b hg with h1 | ⟨h1, h2, _, _⟩
    · have ho := (h.lab o b h1).1
      have ht' := (h.lab o b h1).2 t ht
      simp only [ho, ht', if_true]
      exact hrank o b h1 t ht
    · have ho : ¬ o < s.g.bo := by omega
      simp only [ho, if_false]
      by_cases htb : t < s.g.bo
      · have := hM t htb
        simp only [htb, if_true]
        omega
      · simp only [htb, if_false]
        rcases h2 t ht with h | h <;> omega
  · intro o b hg x hx
    rcases hb o b hg with h1 | ⟨_, _, h3, _⟩
    · have := h.defs o b h1 x hx; omega
    · exact h3 x hx
  · intro k e hk
    rw [hc] at hk
    have := h.cond k e hk; omega
  · intro o b hg x hx
    rcases hb o b hg with h1 | ⟨_, _, _, h4⟩
    · have := h.uses o b h1 x hx; omega
    · exact h4 x hx

/-- What `+fork-sure` leaves (lines 4243 to 4246): the state `sF` after it, from `s0`, for the goal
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

/-- `Forked` of a state with the three blocks. -/
theorem forked_of {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {n0 n1 : Need} (hok : StOK s0)
    (hG : GoalN s0 laz th) (hdr : sF.g.drop = false) (hbo : sF.g.bo = s0.g.bo + 3)
    (hco : sF.g.cond = s0.g.cond) (htg : sF.g.tags = s0.g.tags)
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
      some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s0.g.bo + 2⟩⟩ := by rw [hget, if_pos rfl]
  have g0 : HoonMap.get sF.g.blocks s0.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s0.g.bo + 2⟩⟩ := by
    rw [hget, if_neg (show ¬ s0.g.bo = s0.g.bo + 1 by omega), if_pos rfl]
  have gj : HoonMap.get sF.g.blocks (s0.g.bo + 2) =
      some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [hget, if_neg (show ¬ s0.g.bo + 2 = s0.g.bo + 1 by omega), if_neg (show ¬ s0.g.bo + 2 = s0.g.bo by omega),
      if_pos rfl]
  have gold : ∀ o, o < s0.g.bo → HoonMap.get sF.g.blocks o = HoonMap.get s0.g.blocks o := fun o ho => by
    rw [hget, if_neg (show ¬ o = s0.g.bo + 1 by omega), if_neg (show ¬ o = s0.g.bo by omega),
      if_neg (show ¬ o = s0.g.bo + 2 by omega)]
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s0.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hnedlt : ∀ x ∈ flattenNeed laz.sure.ned, x < s0.g.re := fun x hx =>
    hG.regs x (mem_lazyRegs.2 (Or.inl hx))
  have hu0 : ∀ x, s0.g.re ≤ x → unproxy sF.g.cond x = x := fun x hx => by
    rw [hco]; exact unproxy_fix (cond_none_of_ge hok hx)
  have hun : ∀ x ∈ flattenNeed laz.sure.ned, unproxy sF.g.cond x = x := fun x hx => by
    rw [hco]; exact unproxy_fix (hG.ncond x (mem_lazyRegs.2 (Or.inl hx)))
  have hok' : StOK sF := by
    refine StOK_grow hok hdr (by omega) hre hco (fun x => if x = s0.g.bo + 2 then 0 else 1) ?_
    intro o b hg
    rw [hget] at hg
    by_cases h1 : o = s0.g.bo + 1
    · rw [if_pos h1] at hg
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
    rw [if_neg h1] at hg
    by_cases h2 : o = s0.g.bo
    · rw [if_pos h2] at hg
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
    rw [if_neg h2] at hg
    by_cases h3 : o = s0.g.bo + 2
    · rw [if_pos h3] at hg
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
    rw [if_neg h3] at hg
    exact Or.inl hg
  refine ⟨hok', rfl, rfl, hbo, hre, hco, htg, ?_, rfl, rfl, sh0, sh1, nd0, nd1, apart, fresh, ?_, ?_, ?_, hget⟩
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

/-- The steps before the branches (lines 4243 to 4254): the labels `o-0` and `o-1`, `+fork-sure`, the id of the
region of the branches. -/
def ForkSteps (sur : Sure LS) (t : Nat) (s0 sF : GenSf TM) (o0 o1 : Nat) (sur0 sur1 : Sure LS) (rid : Nat) :
    Prop :=
  ∃ sa sb sc, liftS oo s0 = some (o0, sa) ∧ liftS oo sa = some (o1, sb) ∧
    liftS (forkSure sur t o0 o1) sb = some ((sur0, sur1), sc) ∧ liftS idM sc = some (rid, sF)

theorem ForkSteps.soft {sur : Sure LS} {t : Nat} {s0 sF : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS}
    {rid : Nat} (h : ForkSteps sur t s0 sF o0 o1 sur0 sur1 rid) : sF.soft = s0.soft := by
  obtain ⟨sa, sb, sc, e1, e2, e3, e4⟩ := h
  rw [(liftS_soft e4).1, (liftS_soft e3).1, (liftS_soft e2).1, (liftS_soft e1).1]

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
  refine ⟨forked_of hok hG hdr2 (by show g2.bo + 1 = s0.g.bo + 3; omega) hco2 htg2 ?_ hre2 sh0 sh1 nd0 nd1 hap
    hfresh, hid2, by show g2.id + 1 = s0.g.id + 1; rw [hid2]⟩
  show HoonMap.put (HoonMap.put (HoonMap.put g2.blocks g2.bo _) _ _) _ _ = _
  rw [hbl2, hbo2]
  rfl

/-! ## 4. The steps of the model -/

/-- The steps of the path before the size test: `+fork-sure`, the two branches toward the copies in their region,
`+sect`, the need of the branches after `+past-fork`, the test toward `[%pick yes nuh]`. -/
structure SixNSteps (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s0 : GenSf TM) (o0 o1 : Nat) (sur0 sur1 : Sure LS) (rid : Nat)
    (sF : GenSf TM) (nex1 : NextL LS) (s2 : GenSf TM) (nex0 : NextL LS) (s3 : GenSf TM)
    (res : Lazy LS × Nat × Nat) (s5 : GenSf TM) (lazy : Lazy LS) (nexCond : NextL LS) (s6 : GenSf TM) : Prop where
  hf : ForkSteps laz.sure th.there s0 sF o0 o1 sur0 sur1 rid
  h1 : rr (CGoalL.next (ofSure sur1) (jmp0 o1)) (rid :: region) sF = some (nex1, s2)
  h0 : rq (CGoalL.next (ofSure sur0) (jmp0 o0)) (rid :: region) s2 = some (nex0, s3)
  hsect : liftS (sect nex0 nex1 o0 o1 (rid :: region) sF.g.cond s2.g.cond) s3 = some (res, s5)
  hl : pastFork cod res.1 p = some lazy
  hc : rp (CGoalL.pick (jmp0 res.2.1) (jmp0 res.2.2)) region s5 = some (nexCond, s6)

/-- The steps close no soft call when the three calls close none. -/
theorem SixNSteps.soft {cod : Bell → Option Bool} {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)} {p : Nomm}
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {s0 : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS} {rid : Nat}
    {sF : GenSf TM} {nex1 : NextL LS} {s2 : GenSf TM} {nex0 : NextL LS} {s3 : GenSf TM}
    {res : Lazy LS × Nat × Nat} {s5 : GenSf TM} {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixNSteps cod rp rq rr p laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy nexCond s6)
    (hp : softFree s6 = true → softFree s5 = true) (hq : softFree s3 = true → softFree s2 = true)
    (hr : softFree s2 = true → softFree sF = true) : softFree s6 = true → softFree s0 = true := fun h => by
  rw [← softFree_congr st.hf.soft]
  exact hr (hq (by rw [← softFree_congr (liftS_soft st.hsect).1]; exact hp h))

/-- The path of the model at `mono` `|`, step by step. -/
theorem sixN_steps (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS cod rp rq rr p laz th region s0 = some (nex, s7)) :
    ∃ o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy nexCond s6,
      SixNSteps cod rp rq rr p laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy nexCond s6 ∧
      sixLastS nexCond lazy s6 = some (nex, s7) := by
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
  obtain ⟨lazy, s5', hl, h⟩ := bind_some h
  obtain ⟨hl', e5'⟩ := liftO_eq _ _ _ _ hl
  rw [e5'] at h
  obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
  refine ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6,
    ⟨⟨sa, sb, sc, e1, e2, e3, e4⟩, h1, h0, hs, hl', hc⟩, h⟩

/-- The path of the model at `mono` `&`, step by step: the same steps, every one on the code alone. -/
theorem sixN_steps_H (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextSimpleC cod rp rq rr p laz th region) s0 = some (nex, s7)) :
    ∃ o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy nexCond s6,
      SixNSteps cod (fun g rg => liftS (rp g rg)) (fun g rg => liftS (rq g rg)) (fun g rg => liftS (rr g rg)) p
        laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy nexCond s6 ∧
      liftS (sixLast nexCond lazy) s6 = some (nex, s7) := by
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
  obtain ⟨lazy, s5', hl, h⟩ := bind_some h
  obtain ⟨hl', e5'⟩ := liftO_eq _ _ _ _ hl
  rw [e5'] at h
  rw [liftS_bind] at h
  obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
  refine ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, (lz, yes, nuh), s5, lazy, nexCond, s6,
    ⟨⟨sa, sb, sc, e1, e2, e3, e4⟩, h1, h0, hs, hl', hc⟩, h⟩

/-! ## 5. The case -/

/-- **What the path hands to its static side** (`RunSixS.lean`): the state after `+fork-sure` and the id of the
region of the branches, the goals of the two branches and what they hand back, the result of `+sect` and the state
after it, the two branches as `Branches`; no soft call is open on the way. -/
structure NextMid (s0 sF s2 s3 s5 : GenSf TM) (laz : Lazy LS) (th : Jmp) (o0 o1 : Nat) (sur0 sur1 : Sure LS)
    (rid : Nat) (region : List Nat) (nex0 nex1 : NextL LS) (res : Lazy LS × Nat × Nat) : Prop where
  F : Forked s0 sF laz th o0 o1 sur0 sur1
  rid_eq : rid = s0.g.id
  id : sF.g.id = s0.g.id + 1
  G1 : GoalN sF (ofSure sur1) (jmp0 o1)
  P1 : PostN sF s2 (ofSure sur1) (jmp0 o1) (rid :: region) nex1
  G0 : GoalN s2 (ofSure sur0) (jmp0 o0)
  P0 : PostN s2 s3 (ofSure sur0) (jmp0 o0) (rid :: region) nex0
  res_eq : res = (mk Sure.bunt [((s3.g.bo, nex0.laz), (s3.g.bo + 1, nex1.laz))] [], s3.g.bo, s3.g.bo + 1)
  s5_eq : s5 = sixMid s3 nex0.th nex1.th (rid :: region)
  B : Branches s0 s3 nex0 nex1
  sf3 : softFree s3 = true
  sf2 : softFree s2 = true
  sfF : softFree sF = true

set_option maxHeartbeats 1600000 in
/-- **The path after its steps**: `PostN` and `RunEqN` of the `%6`, with no soft call open in the final state,
on both branches of the size test of line 4280 (`sixLast`).  The three runs `rp`, `rq`, `rr` are any runs that have (RUN): `p` toward a goal
without a need, `q` and `r` toward a goal with one.  The facts of the middle of the path are handed back too
(`NextMid`), for the static side. -/
theorem six_next_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true)
    {s0 : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS} {rid : Nat} {sF : GenSf TM} {nex1 : NextL LS}
    {s2 : GenSf TM} {nex0 : NextL LS} {s3 : GenSf TM} {res : Lazy LS × Nat × Nat} {s5 : GenSf TM}
    {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixNSteps env.cod rp rq rr p laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy
      nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (sixLast nexCond lazy) s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) (hok0 : StOK s0) (hG : GoalN s0 laz th)
    (hpre1 : StatPre sF (CGoalL.next (ofSure sur1) (jmp0 o1)) (rid :: region))
    (hpre0 : softFree s2 = true → GoalN sF (ofSure sur1) (jmp0 o1) →
      StatPre s2 (CGoalL.next (ofSure sur0) (jmp0 o0)) (rid :: region))
    (hpre5 : NextMid s0 sF s2 s3 s5 laz th o0 o1 sur0 sur1 rid region nex0 nex1 res →
      StatPre s5 (CGoalL.pick (jmp0 res.2.1) (jmp0 res.2.2)) region) :
    PostN s0 s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s0 s7 nex ∧
      NextMid s0 sF s2 s3 s5 laz th o0 o1 sur0 sur1 rid region nex0 nex1 res ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨hf, h1, h0, hsect, hl, hc⟩ := st
  -- no soft call is open on the way
  obtain ⟨soft1, hrm⟩ := hr _ _ _ sF s2 nex1 h1
  obtain ⟨softq, hqm⟩ := hq _ _ _ s2 s3 nex0 h0
  obtain ⟨softp, _⟩ := hp _ region s5 s6 nexCond hc trivial
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hsf3 : softFree s3 = true := by rw [← softFree_congr (liftS_soft hsect).1]; exact softp hsf6
  have hsf2 : softFree s2 = true := softq hsf3
  have hsfF : softFree sF = true := soft1 hsf2
  have hsf0 : softFree s0 = true := by rw [← softFree_congr hf.soft]; exact hsfF
  -- `+fork-sure`
  obtain ⟨F, hrid, hidF⟩ := hf.eval hok0 hG
  obtain rfl := F.o0_eq
  obtain rfl := F.o1_eq
  have hbF := F.bo
  have hreF := F.re_le
  -- the no branch, toward the copy at `o-1`
  have G1 : GoalN sF (ofSure sur1) (jmp0 (s0.g.bo + 1)) :=
    { th_args := rfl
      th_blk := ⟨_, F.b1, rfl⟩
      ent := fun q hq => by cases hq
      regs := fun x hx => by rw [lazyRegs_ofSure] at hx; exact (F.fresh x (Or.inr hx)).2
      nodup := by rw [lazyRegs_ofSure]; exact F.nd1
      ncond := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        rw [F.cond]
        exact cond_none_of_ge hok0 (F.fresh x (Or.inr hx)).1 }
  obtain ⟨P1, E1⟩ := hrm hsf2 F.ok G1 hpre1
  have hle1 := P1.bo_le
  have hre1 := P1.re_le
  have hno1 : ∀ o, o < sF.g.bo → HoonMap.get (unpM s2.g) o = HoonMap.get (unpM sF.g) o :=
    fun o ho => P1.frame o ho (fun q hq => by cases hq)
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
        rw [hno1 s0.g.bo (by omega)]; exact F.b0, rfl⟩
      ent := fun q hq => by cases hq
      regs := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        have := (F.fresh x (Or.inl hx)).2; omega
      nodup := by rw [lazyRegs_ofSure]; exact F.nd0
      ncond := fun x hx => by
        rw [lazyRegs_ofSure] at hx
        have hfx := F.fresh x (Or.inl hx)
        cases e : HoonMap.get s2.g.cond x with
        | none => rfl
        | some v =>
          rcases c1 x v e with h | h
          · rw [cond_none_of_ge hok0 hfx.1] at h; cases h
          · omega }
  obtain ⟨P0, E0⟩ := hqm hsf3 P1.ok G0 (hpre0 hsf2 G1)
  have hle0 := P0.bo_le
  have hre0 := P0.re_le
  have hno0 : ∀ o, o < s2.g.bo → HoonMap.get (unpM s3.g) o = HoonMap.get (unpM s2.g) o :=
    fun o ho => P0.frame o ho (fun q hq => by cases hq)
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
  -- what the branches hand to the rest of the case
  obtain ⟨bk1, hbk1, hpar1⟩ := P1.th_blk
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt P1.ok (by rw [hbk1]; rfl)
  have ent1 : ∀ x ∈ entries (A 0) nex1.laz, sF.g.bo ≤ x.o ∧ x.o < s2.g.bo := fun x hx => by
    obtain ⟨a, b⟩ := P1.ent x hx
    rcases a with a | ⟨e, he, _⟩
    · exact ⟨a, unpM_lt P1.ok b⟩
    · cases he
  have ent0 : ∀ x ∈ entries (A 0) nex0.laz, s2.g.bo ≤ x.o ∧ x.o < s3.g.bo := fun x hx => by
    obtain ⟨a, b⟩ := P0.ent x hx
    rcases a with a | ⟨e, he, _⟩
    · exact ⟨a, unpM_lt P0.ok b⟩
    · cases he
  have reg1 : ∀ x ∈ lazyRegs nex1.laz, (sF.g.re ≤ x ∨ x ∈ flattenNeed sur1.ned) ∧ x < s2.g.re := fun x hx => by
    have := P1.regs x hx
    rwa [lazyRegs_ofSure] at this
  have reg0 : ∀ x ∈ lazyRegs nex0.laz, (s2.g.re ≤ x ∨ x ∈ flattenNeed sur0.ned) ∧ x < s3.g.re := fun x hx => by
    have := P0.regs x hx
    rwa [lazyRegs_ofSure] at this
  -- the block of every entry of the branches' needs has a tag inside their region
  have tag0 : ∀ x ∈ entries (A 0) nex0.laz, ∃ t, HoonMap.get s3.g.tags x.o = some t ∧ (rid :: region) <:+ t :=
    fun x hx => by
      obtain ⟨t, ht, h | ⟨q, hq, _⟩⟩ := P0.ent_tag x hx
      · exact ⟨t, ht, h⟩
      · cases hq
  have tag1 : ∀ x ∈ entries (A 0) nex1.laz, ∃ t, HoonMap.get s3.g.tags x.o = some t ∧ (rid :: region) <:+ t :=
    fun x hx => by
      obtain ⟨t, ht, h | ⟨q, hq, _⟩⟩ := P1.ent_tag x hx
      · exact ⟨t, P0.tags _ t (ent1 x hx).2 ht, h⟩
      · cases hq
  have B : Branches s0 s3 nex0 nex1 :=
    { ok := P0.ok
      bo_le := by omega
      re_le := by omega
      keep := fun o h => by
        have := unpM_lt hok0 h
        rw [hno0 o (by omega), hno1 o (by omega), F.frame o this]; exact h
      a0 := P0.th_args
      a1 := P1.th_args
      b0 := P0.th_blk
      b1 := ⟨bk1, by rw [hno0 _ ht1]; exact hbk1, hpar1⟩
      e0 := fun x hx => ⟨by have := ent0 x hx; omega, (P0.ent x hx).2⟩
      e1 := fun x hx => ⟨by have := ent1 x hx; omega, by rw [hno0 _ (ent1 x hx).2]; exact (P1.ent x hx).2⟩
      x01 := fun x hx => by
        have := ent1 x hx
        rcases P0.th_new with h | h
        · omega
        · rw [h]; show x.o ≠ s0.g.bo; omega
      x10 := fun x hx => by have := ent0 x hx; omega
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
      nc0 := P0.ncond
      nc1 := fun x hx => by
        cases e : HoonMap.get s3.g.cond x with
        | none => rfl
        | some v =>
          rcases c0 x v e with h | h
          · rw [P1.ncond x hx] at h; cases h
          · have := (reg1 x hx).2; omega
      tg0 := fun x hx => by obtain ⟨t, ht, _⟩ := tag0 x hx; rw [ht]; rfl
      tg1 := fun x hx => by obtain ⟨t, ht, _⟩ := tag1 x hx; rw [ht]; rfl }
  have M : NextMid s0 sF s2 s3 s5 laz th s0.g.bo (s0.g.bo + 1) sur0 sur1 rid region nex0 nex1
      (mk Sure.bunt [((s3.g.bo, nex0.laz), (s3.g.bo + 1, nex1.laz))] [], s3.g.bo, s3.g.bo + 1) :=
    ⟨F, hrid, hidF, G1, P1, G0, P0, rfl, hs5, B, hsf3, hsf2, hsfF⟩
  obtain ⟨T, ET⟩ := six_tail env code rp p q r hp (CGoalL.next laz th) region (rid :: region) hok0 B hs5 hl hc
    (hpre5 M) nex s7 hlast hsf7 (List.suffix_cons _ _)
  have hle7 := T.bo_le
  have hre7 := T.re_le
  have hsuf : ∀ {l : List Nat}, (rid :: region) <:+ l → region <:+ l := fun h =>
    (List.suffix_cons rid region).trans h
  have fr : ∀ o, o < s0.g.bo → HoonMap.get (unpM s7.g) o = HoonMap.get (unpM s0.g) o := fun o ho => by
    rw [T.frame o (by omega) (fun q hq => by have := ent0 q hq; omega) (fun q hq => by have := ent1 q hq; omega),
      hno0 o (by omega), hno1 o (by omega), F.frame o ho]
  refine ⟨⟨T.ok, by omega, by omega, fun o ho _ => fr o ho, ?keep, T.th_args,
    Or.inl (by have := T.th_new; omega), T.th_blk, ?ent, ?regs, T.nodup, T.ncond, ?cond, ?tags, ?enttag⟩, ?run,
    M, by have := T.th_new; omega⟩
  case keep =>
    intro o b hb
    exact ⟨b, by rw [fr o (unpM_lt hok0 (by rw [hb]; rfl))]; exact hb, rfl⟩
  case ent =>
    intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨Or.inl ?_, a⟩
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
    · obtain ⟨t, ht, hreg⟩ := tag0 q hq
      rw [ht] at htag
      exact Or.inr ⟨by omega, Or.inl (by rw [← Option.some.inj htag]; exact hsuf hreg)⟩
    · obtain ⟨t, ht, hreg⟩ := tag1 q hq
      rw [ht] at htag
      exact Or.inr ⟨by omega, Or.inl (by rw [← Option.some.inj htag]; exact hsuf hreg)⟩
  case tags =>
    intro o t ho h
    exact T.tags o t (by omega) (P0.tags o t (by omega) (P1.tags o t (by omega) (by rw [F.tags]; exact h)))
  case enttag =>
    intro x hx
    obtain ⟨t, ht, h⟩ := T.ent_tag x hx
    refine ⟨t, ht, Or.inl ?_⟩
    rcases h with h | ⟨e, he | he, heo⟩
    · exact h
    · obtain ⟨t0, ht0, hreg⟩ := tag0 e he
      have h7 := T.tags e.o t0 (ent0 e he).2 ht0
      rw [heo, ht] at h7
      rw [Option.some.inj h7]; exact hsuf hreg
    · obtain ⟨t1, ht1', hreg⟩ := tag1 e he
      have h7 := T.tags e.o t1 (by have := ent1 e he; omega) ht1'
      rw [heo, ht] at h7
      rw [Option.some.inj h7]; exact hsuf hreg
  case run =>
    intro σ w subj rs fuel hW hN hRA hO hF hR hS
    have hW0 : WOld w s0 (rs.map (·.1)) := ⟨hW.store, fun y hy => ⟨(hW.frames y hy).1, fun x hx =>
      ⟨((hW.frames y hy).2 x hx).1, fun l hl => ((hW.frames y hy).2 x hx).2 l (List.mem_cons_of_mem _ hl)⟩⟩⟩
    obtain ⟨hRh, hRt⟩ := List.pairwise_cons.1 hRA
    have hWf : ∀ y ∈ w.frames, y.o < s0.g.bo := fun y hy => (hW.frames y hy).1
    -- the riders in a later state, and apart from a copy
    have needs : ∀ (s : GenSf TM), s0.g.re ≤ s.g.re →
        (∀ o, o < s0.g.bo → HoonMap.get (unpM s.g) o = HoonMap.get (unpM s0.g) o) →
        NeedsOK s (rs.map (·.1)) := fun s hre hfr l hl =>
      ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun y hy => by
        have a := (hN l hl).2 y hy
        rw [hfr _ (unpM_lt hok0 a)]; exact a⟩
    have apartC : ∀ (sur : Sure LS), (∀ x ∈ flattenNeed sur.ned, s0.g.re ≤ x) →
        RidersApart ((ofSure sur, A 0) :: rs) := fun sur hfresh =>
      List.pairwise_cons.2 ⟨fun r hr x hx hx' => by
        rw [lazyRegs_ofSure] at hx
        have := hfresh x hx
        have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x hx'
        omega, hRt⟩
    refine ET w subj rs fuel hW0 hN hRt hO hF hR hS ?_ ?_
    · -- the yes branch: (RUN) for `q` in the state after the no branch, then the join
      intro n _ hSq
      obtain ⟨Pp, f, hA, hPs⟩ := hF
      obtain ⟨_, ⟨_, hAq⟩, _⟩ := annot_six hA rfl
      have hFq : Fits code q subj := ⟨Pp, _, hAq, hPs⟩
      have hRq : ∀ x ∈ rs, ridesOn env.cod q x.1 x.2 = true := fun x hx =>
        ridesOn_sub env.cod _ q x.1 x.2 (fun h => (hinted_six env.cod p q r h).2.1) (hR x hx)
      have hE1 : ∀ y ∈ entries subj nex1.laz, sF.g.bo ≤ y.o ∧ y.o < s2.g.bo := fun y hy => by
        obtain ⟨y', hy', ho, _⟩ := entries_o hy
        rw [← ho]; exact ent1 y' hy'
      have hWq : WOld ({ w with frames := entries subj nex1.laz ++ w.frames } : World σ) s2
          (ofSure sur0 :: rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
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
      have hqE : RunSpec.blur (RunNex { w with frames := entries subj nex1.laz ++ w.frames } s3 nex0 subj
            (riders nex0.th.there rs)) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
            | some (Tone.zero v) => K { w with frames := entries subj nex1.laz ++ w.frames } s2
                (CGoalL.next (ofSure sur0) (jmp0 s0.g.bo)) v rs
            | x => x) :=
        E0 _ subj rs n hWq (needs s2 (by omega) (fun o ho => by rw [hno1 o (by omega), F.frame o ho]))
          (apartC sur0 (fun x hx => (F.fresh x (Or.inl hx)).1)) hO hFq hRq hSq
      rw [hqE]
      cases nommF libT (A 0) code n w.trace subj q with
      | none => rfl
      | some tq =>
        cases tq with
        | zero v' =>
          have J := Run_join hsf0 hsf2 hok0 (fun o ho => by rw [hno1 o (by omega), F.frame o ho]) s0.g.bo
            (s0.g.bo + 2) sur0 laz th F.lok0 (by rw [hno1 _ (by omega)]; exact F.b0)
            (by rw [hno1 _ (by omega)]; exact F.bj) (Nat.le_refl _) (by omega) (by omega) F.sh0 F.nd0
            (fun x hx => (F.fresh x (Or.inl hx)).1) hG hnone w (entries subj nex1.laz)
            (fun y hy => by have := hE1 y hy; omega) v' rs hWf hN hRA
          exact congrArg RunSpec.blur J
        | _ => rfl
    · -- the no branch: the entries of the yes branch are at blocks made after it; (RUN) for `r`, then the join
      intro n _ hSr
      obtain ⟨Pp, f, hA, hPs⟩ := hF
      obtain ⟨_, _, ⟨_, hAr⟩⟩ := annot_six hA rfl
      have hFr : Fits code r subj := ⟨Pp, _, hAr, hPs⟩
      have hRr : ∀ x ∈ rs, ridesOn env.cod r x.1 x.2 = true := fun x hx =>
        ridesOn_sub env.cod _ r x.1 x.2 (fun h => (hinted_six env.cod p q r h).2.2) (hR x hx)
      have tr : RunNex { w with frames := entries subj nex0.laz ++ w.frames } s3 nex1 subj
            (riders nex1.th.there rs) = RunNex w s2 nex1 subj (riders nex1.th.there rs) :=
        Run_frame hsf2 hsf3 P1.ok hno0 w { w with frames := entries subj nex0.laz ++ w.frames } rfl rfl rfl
          rfl _ _ (fun x hx m => by
          have z1 : (entries subj nex0.laz).filter (·.o == x) = [] :=
            filter_o_nil (fun y hy => by
              obtain ⟨y', hy', ho, _⟩ := entries_o hy
              have := ent0 y' hy'; omega)
          simp only [List.filter_append, z1, List.nil_append]) nex1.th ht1
      rw [tr]
      have hWr : WOld w sF (ofSure sur1 :: rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
        obtain ⟨hyo, hyr⟩ := hW.frames y hy
        refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
        rw [List.mem_cons] at hl
        rcases hl with rfl | hl
        · rw [lazyRegs_ofSure] at hmem
          have := (F.fresh x (Or.inr hmem)).1
          have := (hyr x hx).1
          omega
        · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
      have hrE : RunSpec.blur (RunNex w s2 nex1 subj (riders nex1.th.there rs)) =
          RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
            | some (Tone.zero v) => K w sF (CGoalL.next (ofSure sur1) (jmp0 (s0.g.bo + 1))) v rs
            | x => x) :=
        E1 w subj rs n hWr (needs sF hreF F.frame) (apartC sur1 (fun x hx => (F.fresh x (Or.inr hx)).1)) hO hFr
          hRr hSr
      rw [hrE]
      cases nommF libT (A 0) code n w.trace subj r with
      | none => rfl
      | some tq =>
        cases tq with
        | zero v' =>
          have J : Run w sF (jmp0 (s0.g.bo + 1)) (about v' (s0.g.bo + 1) (ofSure sur1) ++
              riders (s0.g.bo + 1) rs) = Run w s0 th (about v' th.there laz ++ riders th.there rs) :=
            Run_join hsf0 hsfF hok0 F.frame (s0.g.bo + 1) (s0.g.bo + 2) sur1 laz th F.lok1 F.b1 F.bj (by omega)
              (by omega) (by omega) F.sh1 F.nd1 (fun x hx => (F.fresh x (Or.inr hx)).1) hG hnone w []
              (fun y hy => by cases hy) v' rs hWf hN hRA
          exact congrArg RunSpec.blur J
        | _ => rfl

/-- **`[%6 p q r]` toward `[%next laz th]` on the path without lazy needs closes no soft call, `mono` `|`**
(the model of lines 4241 to 4285, both branches of the size test of line 4280), when the three calls of `$`
close none.  (RUN) of the path is `six_next_simple` of `RunSixS.lean`: it takes the static law of the three runs
too. -/
theorem six_next_simple_soft (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS env.cod rp rq rr p laz th region s0 = some (nex, s7)) (hsf : softFree s7 = true) :
    softFree s0 = true := by
  obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6, st, hb⟩ :=
    sixN_steps env.cod rp rq rr p laz th region s0 s7 nex h
  exact st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ _ st.h0).1 (hr _ _ _ _ _ _ st.h1).1
    ((twin_sixLast nexCond lazy).toLift hb hsf).1

/-- **The same at `mono` `&`**, for the model `sixNextSimpleC` over runs on the code alone. -/
theorem six_next_simple_soft_H (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawG (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNG (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNG (fun g rg => liftS (rr g rg)) env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextSimpleC env.cod rp rq rr p laz th region) s0 = some (nex, s7))
    (hsf : softFree s7 = true) : softFree s0 = true := by
  obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6, st, hb⟩ :=
    sixN_steps_H env.cod rp rq rr p laz th region s0 s7 nex h
  exact st.soft (hp _ _ _ _ _ st.hc trivial).1 (hq _ _ _ _ _ _ st.h0).1 (hr _ _ _ _ _ _ st.h1).1
    (by rw [← softFree_congr (liftS_soft hb).1]; exact hsf)

end Formalization.SkaModel.RunSpec
