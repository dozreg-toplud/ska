import proofs.Sound.Run.RunConsN
import proofs.Sound.Run.RunSpread
import proofs.Sound.Run.RunSixSoft
import proofs.Sound.Run.RunKernSoft
import proofs.Sound.Run.RunHintStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The law of `+spread`

`+spread` takes the need of a goal and a shape.  At the shape `~` it is `+kerf`: one register at a new block.  At a
pair it is `+split`, then `+spread` of the tail, then `+spread` of the head toward the block that the tail handed
back.  `spread_law` is `SpreadLaw` (`RunSpread.lean`) at every shape, by induction on the shape.

1. `split_unused`: a register that occurs nowhere occurs nowhere behind `+split`.
2. `PostN.renew`: what a step hands back, with another need at the same new block.
3. `ReqEq.pair`: the request of a pair of needs without looks is the requests of its halves.
4. `spread_law`.  The pair is the cons of `RunConsN.lean` (`cons_next`) without `+past` and without `+copy`: the head
   half of the need rides across the tail, and the parts of the tail ride across the head.

## What was tried against the statement

* The run at the form `whole`.  The field `run` of `SpreadPostS` first said that the old code meets the need in the form
  `whole`.  This is false.  Take the shape `[%c ~ ~]`, the need `[%lax 2 3 [%this 4] [%this 5]]` without entries, a
  target that returns register 2, and the product `[7 8]`.  `+spread` gives the registers 7 and 6 at block 4, and the new
  code returns 1, since `+split` writes the flag of a `%lax` that is met in parts.  In the form `whole` the flag is 0, so
  the old code returns 0.  The field now says that there is ONE form `F`, chosen before the world, the product and
  the riders.  At this value `F` meets the `%lax` in parts, and both sides return 1.
* A form that depends on the product.  The readers choose their form before they know the product, so
  `∃ F` behind the noun would be too weak for them.  The forms of the halves come from the laws of the halves, and
  `split_runS` gives the form of the whole from them before it takes the nouns.
* An atom as the product at a pair.  `+split` takes the parts of the noun, so the run would crash at another place than
  the old code.  The premise `(ret.parts v).isSome` excludes it.
* The two halves at one soft label.  An entry of the head and an entry of the tail share a block only where the
  block is no soft label (`split_runS`), so the head half keeps its labels while the tail is spread.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Lazy

variable {Ev : Prop} {gul : Noun}

/-! ## 1. `+split` keeps a register that occurs nowhere -/

/-- A register that occurs nowhere is quiet at every block. -/
theorem Unused.quiet {s : GenSf TM} {x : Nat} (h : Unused s x) (ep : Nat) : Quiet s ep x where
  blk := fun y b hb _ => h.blk y b hb
  epi := fun b hb hm => h.blk ep b hb (by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hm
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hx⟩)
    · exact List.mem_append_right _ hm)
  nprox := h.nprox
  ndef := h.ndef
  call := h.call

/-- A register that is quiet at two blocks and is no parameter occurs nowhere. -/
theorem Unused.ofQuiet {s : GenSf TM} {x a b : Nat} (hab : a ≠ b) (ha : Quiet s a x) (hb : Quiet s b x)
    (hp : ∀ y b, HoonMap.get (unpM s.g) y = some b → x ∉ b.par) : Unused s x where
  blk := fun y b' hb' => by
    by_cases h : y = a
    · exact hb.blk y b' hb' (by rw [h]; exact hab)
    · exact ha.blk y b' hb' h
  nprox := ha.nprox
  ndef := ha.ndef
  call := ha.call
  par := hp

/-- **`+split` keeps a register that occurs nowhere** and is not of the need of the goal. -/
theorem split_unused {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) {x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs nex.laz)
    (hu : Unused s x) : Unused s' x := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := splitLS_splW h hok
  obtain ⟨hok1, hW, hTr⟩ := SplitPre.ofGoal (hed := hed) (tel := tel) hok G hkeys hSP k1
  have u1 : Unused (hopS s nex.th) x :=
    hu.emitOf rfl (fun _ => rfl) rfl ⟨[], [], Termin.hop nex.th⟩
      (fun y hy => by simp [Opt.finRegs, Opt.jmpRegs, G.th_args] at hy)
  have N := SplW.names _ M hok1 hW
  have q : ∀ ep, ep < s.g.bo + 1 → Quiet s' ep x := fun ep hep =>
    N x ep hx (fun h => hxl (by rw [← hTr]; exact h)) hep (fun h => h) (u1.quiet ep)
  have hth := G.th_lt hok
  refine Unused.ofQuiet (a := nex.th.there) (b := s.g.bo) (Nat.ne_of_lt hth) (q _ (Nat.lt_succ_of_lt hth))
    (q _ (Nat.lt_succ_self _)) (fun y b hb => ?_)
  have hcond : s'.g.cond = (hopS s nex.th).g.cond :=
    (M.frontD (D := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)).1
  cases h0 : HoonMap.get (hopS s nex.th).g.blocks y with
  | none =>
    rw [get_unpM, (M.finKeep y).2 h0] at hb; cases hb
  | some b0 =>
    obtain ⟨K, hK⟩ := (M.finKeep y).1 b0 h0
    rw [get_unpM, hK] at hb
    cases hb
    have h1 := u1.par y (renBlob (unproxy (hopS s nex.th).g.cond) b0) (by rw [get_unpM, h0]; rfl)
    rw [← hcond] at h1
    exact h1

/-! ## 2. Another need at the block handed back -/

/-- **What a step hands back, with another need `Y`** at the same block, a new one: the clauses that name the need are
given for `Y`. -/
theorem PostN.renew {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {X Y : Lazy LS} {j : Jmp}
    {W W' : Prop} (P : PostN sa sb laz th region ⟨X, j⟩ W) (hge : sa.g.bo ≤ j.there)
    (ent : ∀ q ∈ entries (A 0) Y whole,
      (sa.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) laz whole, e.o = q.o) ∧ EntAt sb q.o)
    (entReg : EntReg sa laz Y)
    (regs : ∀ r ∈ lazyRegs Y, (sa.g.re ≤ r ∨ r ∈ lazyRegs laz) ∧ r < sb.g.re)
    (nodup : (lazyRegs Y).Nodup) (ncond : ∀ r ∈ lazyRegs Y, HoonMap.get sb.g.cond r = none)
    (ent_tag : ∀ q ∈ entries (A 0) Y whole, ∀ t, (HoonMap.get sb.g.tags q.o = some t ∨
        ∃ p, HoonMap.get sb.sofp q.o = some p ∧ HoonMap.get sb.g.tags p.o = some t) →
      region <:+ t ∨ ∃ q' ∈ entries (A 0) laz whole, HoonMap.get sa.g.tags q'.o = some t ∨
        ∃ p', HoonMap.get sa.sofp q'.o = some p' ∧ HoonMap.get sa.g.tags p'.o = some t)
    (blk : ∀ o, o < sa.g.bo → SoftBlk sb Y o → SoftBlk sa laz o)
    (lax : laxOK Y = true) (norm : NormA Y) (normB : NormB Y) (keys : KeysOK Y)
    (lab_new : ∀ q ∈ entries (A 0) Y whole, ∀ p, HoonMap.get sb.sofp q.o = some p →
      sa.g.bo ≤ p.o ∨ ∃ e ∈ entries (A 0) laz whole, ∃ p', HoonMap.get sa.sofp e.o = some p' ∧ p'.o = p.o)
    (once : Once sb Y) (ownE : ∀ q ∈ entries (A 0) Y whole, Own sb q.o)
    (celE : ∀ q ∈ entries (A 0) Y whole, CelLab sb q.o) (parE : ∀ q ∈ entries (A 0) Y whole, NoPar sb q.o)
    (fam : FamP sa sb laz Y)
    (vw : W' → Total.VwTodo → StOK sa → GoalN sa laz th → Total.VwN sa sb laz th ⟨Y, j⟩) :
    PostN sa sb laz th region ⟨Y, j⟩ W' where
  ok := P.ok
  bo_le := P.bo_le
  re_le := P.re_le
  frame := P.frame
  soft_keys := P.soft_keys
  soft_old := P.soft_old
  sofp_old := P.sofp_old
  cond_old := P.cond_old
  keep := P.keep
  front := P.front
  th_args := P.th_args
  th_new := P.th_new
  th_blk := P.th_blk
  ent := ent
  entReg := entReg
  th_soft := P.th_soft
  regs := regs
  nodup := nodup
  ncond := ncond
  cond := P.cond
  tags := P.tags
  ent_tag := ent_tag
  blk := blk
  lax := lax
  norm := norm
  normB := normB
  keys := keys
  lab_new := lab_new
  req_old := P.req_old
  th_lax := fun h _ => absurd h (Nat.not_lt.2 hge)
  defs := P.defs
  once := once
  own := ⟨P.own.old, P.own.th, ⟨fun _ => P.own.th hge, ownE⟩⟩
  vw := vw
  jumps := P.jumps
  th_nojmp := P.th_nojmp
  edges := P.edges
  born := P.born
  chain := P.chain
  shape := P.shape
  celKeep := P.celKeep
  parKeep := P.parKeep
  celG := ⟨P.celG.thC, celE, parE⟩
  fam := fam
  names := P.names

/-! ## 3. The need of the parts -/

/-- The need of a shape holds no `%lax`, no pair of two `%none`s and no `%both`. -/
theorem NedOf.tidy : ∀ {ret : Rets} {n : Need}, NedOf ret n →
    n ≠ Need.none ∧ laxIn false n = true ∧ NoPNN n ∧ NoBNN n
  | Rets.one, n, h => by
    obtain ⟨r, rfl⟩ := h.one
    exact ⟨(nomatch ·), rfl, trivial, trivial⟩
  | Rets.pair p q, n, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := h.pair
    obtain ⟨a1, a2, a3, a4⟩ := ha.tidy
    obtain ⟨_, b2, b3, b4⟩ := hb.tidy
    refine ⟨(nomatch ·), ?_, ⟨fun e => a1 e.1, a3, b3⟩, ⟨a4, b4⟩⟩
    show (!false && laxIn false a && laxIn false b) = true
    rw [a2, b2]; rfl

/-- **The request of a pair of needs without looks about a cell** is the requests of its halves about the halves. -/
theorem ReqEq.pair (o : Nat) (p q : Need) (a b : Noun) (f : Form) (L : List Req) :
    ReqEq (⟨o, ⟨Need.pair p q, HoonSet.empty⟩, Noun.cell a b, f⟩ :: L)
      (⟨o, ⟨p, HoonSet.empty⟩, a, f⟩ :: ⟨o, ⟨q, HoonSet.empty⟩, b, f⟩ :: L) := by
  have e : ∀ (n : Need) (v : Noun) (m : Regs),
      fillReq m (⟨o, ⟨n, HoonSet.empty⟩, v, f⟩ : Req) = fillNeed f n v m := fun n v m => by
    unfold fillReq
    exact ite_eq_left rfl
  intro x m
  simp only [List.filter_cons]
  by_cases hx : (o == x) = true
  · simp only [hx, ite_true, fills_cons, e]
    show ((fillNeed f p a m).bind (fillNeed f q b)).bind _ = _
    cases fillNeed f p a m <;> rfl
  · simp only [hx]
    rfl

/-- An environment to name (the laws of the steps speak of one; nothing here reads it). -/
private def env0 : CallEnv :=
  ⟨fun _ => none, fun _ => NeedOrd.none, fun _ => false, fun _ => none, fun _ => none, fun _ _ _ _ _ => false,
    fun _ => none, fun _ => none, Rets.one⟩

/-! ## 4. The law -/

/-- The shape `~`: `+kerf`. -/
theorem spread_one {E : GenSf TM → Req → Prop} (hE : EntClass E) (need : Bell → Option NeedOrd) (mine : Rets) :
    SpreadLaw (blT := blT) (blO := blO) (blG := blG) gul (Ents E) (EnvIf Ev need mine) Rets.one := by
  intro laz th region s s' regs out h _ hok hG gE hst
  have hnorm : NormA laz := hst.norm laz (List.mem_singleton.2 rfl)
  have hkeys : KeysOK laz := hst.keys laz (List.mem_singleton.2 rfl)
  have hnormB : NormB laz := hst.normB laz (List.mem_singleton.2 rfl)
  unfold spreadS at h
  obtain ⟨⟨o, r⟩, s1, hk, h⟩ := bind_some h
  cases h
  have KF := kerf_lawS (gul := gul) hk hok hG hkeys (fun q hq => hE.sh _ _ (gE q hq)) hnorm hnormB
  have P0 : PostN s' s' (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 out) region
      ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 out⟩ :=
    PostN.same region KF.ok (kerf_goalN hok KF)
      (StatPre.of_next ⟨trivial, fun q hq => by cases hq⟩ (keysOK_ofSure _) rfl ⟨trivial, fun q hq => by cases hq⟩)
      rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl
  refine ⟨Need.this r, rfl, ?_⟩
  exact
    { ned := trivial
      post := (kerf_thenS (gul := gul) (ans := default) KF P0
        (RunEqNA.id env0 (fun _ => none) s' _ (jmp0 out))).1
      out_ge := by rw [KF.o_eq]; exact Nat.le_refl _
      regs_ge := fun x hx => by
        rw [List.mem_singleton.1 hx, KF.r_eq]; exact Nat.le_refl _
      soft_keys := KF.soft_keys
      unused := fun x hx hxl hu => kerf_unusedS hk hok hG hkeys hx hxl hu
      run := ⟨whole, fun w v rs _ hW hN hRA hLA =>
        congrArg RunSpec.blur (KF.run w v whole rs hW hN hRA hLA)⟩ }

set_option maxHeartbeats 3200000 in
/-- A pair of shapes: `+split`, the tail, the head. -/
theorem spread_pair {E : GenSf TM → Req → Prop} (hE : EntClass E) (hPc : ∀ s q, E s q → PieceQ s q)
    (need : Bell → Option NeedOrd) (mine : Rets) {p q : Rets}
    (IHp : SpreadLaw (blT := blT) (blO := blO) (blG := blG) gul (Ents E) (EnvIf Ev need mine) p)
    (IHq : SpreadLaw (blT := blT) (blO := blO) (blG := blG) gul (Ents E) (EnvIf Ev need mine) q) :
    SpreadLaw (blT := blT) (blO := blO) (blG := blG) gul (Ents E) (EnvIf Ev need mine) (Rets.pair p q) := by
  intro laz th region s1 s4 regs out h hp1 hok G gE hst
  have hnorm : NormA laz := hst.norm laz (List.mem_singleton.2 rfl)
  have hkeys : KeysOK laz := hst.keys laz (List.mem_singleton.2 rfl)
  have hlax : laxOK laz = true := hst.lax laz (List.mem_singleton.2 rfl)
  have hSP1 : SoftPiece s1 laz := fun q hq => hPc _ _ (gE q hq)
  rw [spreadS] at h
  obtain ⟨⟨hed, tel, o⟩, s2, h1, h⟩ := bind_some h
  obtain ⟨⟨rt, ot⟩, s3, h2, h⟩ := bind_some h
  obtain ⟨⟨rh, oh⟩, s4', h3, h⟩ := bind_some h
  cases h
  -- `+split`, as in `cons_next`
  obtain ⟨hLS, ok2, so2, o_eq, bo_lt, re2, cd2, regs2, nd2, sofpF, entC, keep2, oblk, frame2, tags2, kh, kt, aHT, lh, lt,
    hNrm, run2⟩ := split_runS (gul := gul) h1 hok G hlax hkeys hSP1
  obtain ⟨⟨nmh, nmt⟩, hNB⟩ := hNrm hnorm
  obtain ⟨bh, bt⟩ := hNB (hst.normB laz (List.mem_singleton.2 rfl))
  obtain ⟨ndh, ndt, ndht⟩ := List.nodup_append.1 nd2
  have entW : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, ∃ e ∈ entries (A 0) laz whole,
      (HoonMap.get s1.sofp e.o = none ∧ q.o = e.o ∧ HoonMap.get s2.sofp q.o = none) ∨
      ∃ p p', HoonMap.get s1.sofp e.o = some p ∧ s1.g.bo < q.o ∧ q.o < s2.g.bo ∧
        HoonMap.get s2.sofp q.o = some p' ∧ p'.o = p.o := fun q hq => by
    obtain ⟨e, he, h⟩ := entC q hq
    exact ⟨e, he, h.imp (fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩) (fun ⟨p, p', a, b, c, d, f, _⟩ => ⟨p, p', a, b, c, d, f⟩)⟩
  obtain ⟨hD1, hO2⟩ := split_defs h1 hok G hlax hkeys hSP1
  have hNJo : NoJmp s2 o := by
    have h3 := G.th_lt hok
    exact split_noJmp h1 hok so2 (NoJmp.of_ge hok (by omega)) (by show o ≠ th.there; omega)
  have hEJ : EJ s1.g.bo s1 s2 (fun t => t = th.there) :=
    split_ej h1 hok so2 (G.th_lt hok) keep2 (by rw [← o_eq]; exact oblk)
  have hFS : FamG s1 laz → FamG s2 hed ∧ FamG s2 tel ∧ FamFr s1 s2 := fun hG =>
    split_fam (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hG
  have hSh12 : BlkShape s1 → BlkShape s2 := fun hS =>
    split_shape (nex := ⟨laz, th⟩) h1 hok (G.th_lt hok)
      G.th_args (par_nil_of_unp G.th_blk) hS G.ncond so2 G.cel frame2
      (split_rawOnce (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hS.once)
  have KCS := split_celKeep h1 hok
  have PKS := split_parKeep h1 hok
  have hERX : ∀ X : Lazy LS,
      (∀ q ∈ entries (A 0) X whole, q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole) → EntReg s1 laz X :=
    fun X hX q hq hlt r hr => by
      obtain ⟨e, he, h | ⟨p, p', _, h1', _⟩⟩ := entC ⟨q.o, q.sure, A 0, whole⟩ (hX _ (List.mem_map.2 ⟨q, hq, rfl⟩))
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact (h.2.2.2 r hr).imp_right fun h' => ⟨e0, he0, h.2.1.symm, h'⟩
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_of_lt h1'))
  have Fh : PostNH s1 s2 laz th region ⟨hed, jmp0 o⟩ :=
    PostN.ofFrontS region hok G hLS (split_bk h1 hok G hlax hkeys (fun q hq => hE.sh _ _ (gE q hq))) ok2 so2 o_eq bo_lt re2 cd2 tags2 sofpF frame2 keep2 (split_front (nex := ⟨laz, th⟩) h1 hok cd2) oblk
      (fun q hq => entW q (List.mem_append_left _ hq))
      (fun x hx => regs2 x (List.mem_append_left _ hx)) ndh nmh bh kh lh (split_jmps h1 hok so2) hD1
      (fun x hx => hO2 x (List.mem_append_left _ hx)) hNJo hEJ (fun hG => ⟨(hFS hG).1, (hFS hG).2.2⟩)
      (split_names (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1) hSh12 KCS.1 PKS
      (by rw [o_eq]; exact celG_ofFront hok ok2 G KCS.1 PKS KCS.2 (fun q hq => entW q (List.mem_append_left _ hq)))
      (hERX _ (fun q hq => List.mem_append_left _ hq))
  have Ft : PostNH s1 s2 laz th region ⟨tel, jmp0 o⟩ :=
    PostN.ofFrontS region hok G hLS (split_bk h1 hok G hlax hkeys (fun q hq => hE.sh _ _ (gE q hq))) ok2 so2 o_eq bo_lt re2 cd2 tags2 sofpF frame2 keep2 (split_front (nex := ⟨laz, th⟩) h1 hok cd2) oblk
      (fun q hq => entW q (List.mem_append_right _ hq))
      (fun x hx => regs2 x (List.mem_append_right _ hx)) ndt nmt bt kt lt (split_jmps h1 hok so2) hD1
      (fun x hx => hO2 x (List.mem_append_right _ hx)) hNJo hEJ (fun hG => ⟨(hFS hG).2.1, (hFS hG).2.2⟩)
      (split_names (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1) hSh12 KCS.1 PKS
      (by rw [o_eq]; exact celG_ofFront hok ok2 G KCS.1 PKS KCS.2 (fun q hq => entW q (List.mem_append_right _ hq)))
      (hERX _ (fun q hq => List.mem_append_right _ hq))
  have hp2 : EnvIf Ev need mine s2 := PreOK.envIf.same so2 hp1
  have gX : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, E s2 q := fun q hq => by
    obtain ⟨e, he, h | ⟨p, p', hp', _, _, hq', hpo, hnl, hrg, hTr⟩⟩ := entC q hq
    · exact hE.blk _ _ h.2.2.1
    · refine hE.part s1 s2 e q p p' (gE e he) hp' hq' hpo (by rw [so2]) hnl (fun c hc x hx r hr hrx => ?_)
        (fun c hc => hTr c.ned (hok.soft.regs p.o c hc).1)
      rcases hrg r hr with h | h
      · have := (hok.soft.req p.o c hc x hx).2 r hrx; omega
      · exact h
  have gh2 : Ents E s2 hed := fun q hq => gX q (List.mem_append_left _ hq)
  have gt2 : Ents E s2 tel := fun q hq => gX q (List.mem_append_right _ hq)
  have oldX : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, q.o < s1.g.bo →
      HoonMap.get s2.sofp q.o = none := fun q hq hlt => by
    obtain ⟨e, he, h | ⟨p, p', _, h1, _⟩⟩ := entW q hq
    · exact h.2.2
    · omega
  -- the tail
  obtain ⟨nt, rfl, Sq⟩ := IHq tel (jmp0 o) region s2 s3 rt ot h2 hp2 ok2 Ft.goalN gt2 (StatPre.of_next nmt kt lt bt)
  have Pq := Sq.post
  have b12 := Ft.bo_le
  have r12 := Ft.re_le
  have b23 := Pq.bo_le
  have r23 := Pq.re_le
  have ot_ge := Sq.out_ge
  have hp3 : EnvIf Ev need mine s3 :=
    PreOK.envIf s2 s3 (RecK.of_reqOld ok2.softTop Sq.soft_keys Pq.req_old) hp2
  -- the head half behind the tail
  have hltH : ∀ q ∈ entries (A 0) hed whole, q.o < s2.g.bo := fun q hq => (Fh.ent q hq).2.lt ok2
  have tr23 : ∀ q ∈ entries (A 0) hed whole, HoonMap.get s3.sofp q.o = HoonMap.get s2.sofp q.o := fun q hq => by
    by_cases hex : ∃ e ∈ entries (A 0) tel whole, e.o = q.o
    · obtain ⟨e, he, heq⟩ := hex
      have h3 := aHT q hq e he heq.symm
      rw [h3]; exact (EntAt.keepN ok2 Pq (Fh.ent q hq).2 h3).2
    · exact Pq.sofp_old q.o (hltH q hq) (fun e he h => hex ⟨e, he, h⟩)
  have eh3 : ∀ q ∈ entries (A 0) hed whole, EntAt s3 q.o := fun q hq => by
    cases h3 : HoonMap.get s2.sofp q.o with
    | none => exact (EntAt.keepN ok2 Pq (Fh.ent q hq).2 h3).1
    | some p0 => exact Or.inr (by rw [tr23 q hq, h3]; rfl)
  have dHT : ∀ x, x ∈ lazyRegs hed → x ∈ lazyRegs tel → False := fun x h1 h2 => ndht x h1 x h2 rfl
  have gh3 : Ents E s3 hed := fun q hq => by
    refine hE.grow s2 s3 q (gh2 q hq) (tr23 q hq) (fun p hp c' hc' => ?_)
    obtain ⟨c, hc, hb, hn, hk, _, _, _, hr⟩ := Pq.req_old p.o (ok2.lab_lt hp) c' hc'
    refine ⟨c, hc, hb, hn, hk, fun y hy => (hr y hy).imp id (fun h r hr1 hr2 => ?_)⟩
    have hrH : r ∈ lazyRegs hed := entries_regs hq r hr2
    rcases h r hr1 with h | h
    · have := (Fh.regs r hrH).2; omega
    · exact dHT r hrH h
  have hF3 : FamG s1 laz → FamG s3 hed ∧ FamG s3 (ofSure ⟨nt, HoonSet.empty⟩) ∧ FamFr s1 s3 := fun hG => by
    obtain ⟨g2h, g2t, f12⟩ := hFS hG
    obtain ⟨g3, f23⟩ := Pq.fam g2t
    exact ⟨FamG.fly f23 g3.1 ⟨g2h.2.1, g2h.2.2⟩ (fun r hr => (Fh.regs r hr).2)
      (fun e he => tr23 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)), g3, f12.trans f23 r12⟩
  have PQ1 : PostNH s1 s3 laz th region ⟨ofSure ⟨nt, HoonSet.empty⟩, jmp0 ot⟩ := Ft.then Pq.toH
  have PH3 : PostNH s1 s3 laz th region ⟨hed, jmp0 ot⟩ :=
    PQ1.renew (by show s1.g.bo ≤ ot; omega)
      (fun x hx => ⟨(Fh.ent x hx).1, eh3 x hx⟩) Fh.entReg
      (fun r hr => ⟨(Fh.regs r hr).1, Nat.lt_of_lt_of_le (Fh.regs r hr).2 r23⟩) Fh.nodup
      (fun r hr => by rw [Pq.cond_old r (Fh.regs r hr).2]; exact Fh.ncond r hr)
      (fun x hx t ht => Fh.ent_tag x hx t (by
        rcases ht with ht | ⟨p0, hp0, ht⟩
        · exact Or.inl (by rw [← Pq.tags x.o (hltH x hx)]; exact ht)
        · rw [tr23 x hx] at hp0
          exact Or.inr ⟨p0, hp0, by rw [← Pq.tags p0.o (ok2.lab_lt hp0)]; exact ht⟩))
      (fun o' ho' ⟨x, hx, p0, hp0, hb⟩ => by
        rw [tr23 x hx] at hp0
        refine Fh.blk o' ho' ⟨x, hx, p0, hp0, ?_⟩
        rcases hb with hb | ⟨c', hc', hd⟩
        · exact Or.inl hb
        · obtain ⟨c, hc, _, _, _, hh, _⟩ := Pq.req_old p0.o (ok2.lab_lt hp0) c' hc'
          exact Or.inr ⟨c, hc, by rw [← hh]; exact hd⟩)
      Fh.lax Fh.norm Fh.normB Fh.keys
      (fun x hx p0 hp0 => Fh.lab_new x hx p0 (by rw [← tr23 x hx]; exact hp0))
      (fun r hr => Pq.defs r (Fh.regs r hr).2 (fun h => dHT r hr h) (Fh.once r hr))
      (fun q hq => Pq.own.old.1 _ (hltH q hq) (Fh.own.g.ent q hq))
      (fun q hq => Pq.celKeep _ (hltH q hq) (Fh.celG.entC q hq))
      (fun q hq => Pq.parKeep _ (hltH q hq) (Fh.celG.entP q hq))
      (fun hG => ⟨(hF3 hG).1, (hF3 hG).2.2⟩) (fun w => w.elim)
  -- the head
  obtain ⟨nh, rfl, Sp⟩ := IHp hed (jmp0 ot) region s3 s4 rh out h3 hp3 PH3.ok PH3.goalN gh3
    (StatPre.of_next nmh kh lh bh)
  have Pp := Sp.post
  have b34 := Pp.bo_le
  have r34 := Pp.re_le
  have oh_ge := Sp.out_ge
  have hNt : ∀ r ∈ flattenNeed nt, s2.g.re ≤ r ∧ r < s3.g.re := fun r hr =>
    ⟨Sq.regs_ge r hr, (Pq.regs r (by rw [lazyRegs_ofSure]; exact hr)).2⟩
  have hNh : ∀ r ∈ flattenNeed nh, s3.g.re ≤ r ∧ r < s4.g.re := fun r hr =>
    ⟨Sp.regs_ge r hr, (Pp.regs r (by rw [lazyRegs_ofSure]; exact hr)).2⟩
  have hNtH : ∀ r ∈ flattenNeed nt, r ∉ lazyRegs hed := fun r hr hm => by
    have := (hNt r hr).1; have := (Fh.regs r hm).2; omega
  have ndN : (flattenNeed nh ++ flattenNeed nt).Nodup :=
    List.nodup_append.2 ⟨by have := Pp.nodup; rw [lazyRegs_ofSure] at this; exact this,
      by have := Pq.nodup; rw [lazyRegs_ofSure] at this; exact this,
      fun a ha b hb e => by have := (hNh a ha).1; have := (hNt b hb).2; omega⟩
  have PA : PostNH s1 s4 laz th region ⟨ofSure ⟨nh, HoonSet.empty⟩, jmp0 out⟩ := PH3.then Pp.toH
  have hNed : NedOf (Rets.pair p q) (Need.pair nh nt) := ⟨Sp.ned, Sq.ned⟩
  obtain ⟨_, td1, td2, td3⟩ := hNed.tidy
  have hmem : ∀ r, r ∈ lazyRegs (ofSure (⟨Need.pair nh nt, HoonSet.empty⟩ : Sure LS)) →
      r ∈ flattenNeed nh ∨ r ∈ flattenNeed nt := fun r hr => by
    rw [lazyRegs_ofSure] at hr; exact List.mem_append.1 hr
  -- nothing jumps to the blocks handed back
  have hNJ3 : NoJmp s3 ot := Pq.th_nojmp (NoJmp.of_ge ok2 ot_ge)
  have hNJ4 : NoJmp s4 out := Pp.th_nojmp (NoJmp.of_ge PH3.ok oh_ge)
  have hV : Total.VwTodo → Total.VwN s1 s4 laz th ⟨ofSure ⟨Need.pair nh nt, HoonSet.empty⟩, jmp0 out⟩ := fun hT => by
    have S12 := Total.VwG.splitS hok G hlax hkeys hSP1 h1
    have S12' := S12.congrB (Eb' := tel.ents ++ hed.ents)
      (gb' := flattenNeed tel.sure.ned ++ flattenNeed hed.sure.ned)
      (fun e => by simp only [List.mem_append]; exact Or.comm) (fun r => by simp only [List.mem_append]; exact Or.comm)
    have V23 := Pq.vw trivial hT ok2 Ft.goalN
    have A13 := Total.VwG.rideThen (nq := ⟨tel, jmp0 o⟩) (R := hed.ents) (Xr := flattenNeed hed.sure.ned) S12' V23
      Ft.bo_le Ft.re_le Ft.entL Fh.entL (Ft.softWas G) (fun r hr => (Ft.regs r hr).1)
      (fun r hr => (Fh.regs r (Total.mem_sideRegs_lazy.1 hr)).1)
      (fun e he => hltH ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
      (fun q hq hs e he heq => by
        have h0 := aHT ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
          ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩) heq
        have h0' : HoonMap.get s2.sofp e.o = none := h0
        rw [← heq, h0'] at hs; cases hs)
      (fun r hr => ⟨(Fh.regs r (Total.mem_sideRegs_lazy.1 hr)).2,
        fun hm => dHT r (Total.mem_sideRegs_lazy.1 hr) hm⟩)
      (fun F _ => Total.EntFar.of_noJmp Pq.ok.sofp hNJ3.blk Pq.th_soft _)
    have A13' := A13.congrB (Eb' := hed.ents ++ [])
      (gb' := flattenNeed hed.sure.ned ++ flattenNeed nt)
      (fun e => by simp [ofSure]) (fun r => by simp only [List.mem_append, ofSure]; exact Or.comm)
    have V34 := Pp.vw trivial hT PH3.ok PH3.goalN
    have A14 := Total.VwG.rideThen (nq := ⟨hed, jmp0 ot⟩) (R := []) (Xr := flattenNeed nt) A13' V34
      PH3.bo_le PH3.re_le PH3.entL (fun q hq => by cases hq) (PH3.softWas G) (fun r hr => (PH3.regs r hr).1)
      (fun r hr => Or.inl (by
        have := (hNt r (Total.mem_sideRegs_nil.1 hr)).1; omega))
      (fun e he => by cases he) (fun _ _ _ e he => by cases he)
      (fun r hr => ⟨(hNt r (Total.mem_sideRegs_nil.1 hr)).2, hNtH r (Total.mem_sideRegs_nil.1 hr)⟩)
      (fun F _ => Total.EntFar.of_noJmp Pp.ok.sofp hNJ4.blk Pp.th_soft _)
    exact Total.VwG.toN (A14.congrB (fun e => by simp [ofSure]) (fun r => Iff.rfl))
  refine ⟨Need.pair nh nt, rfl, ?_⟩
  refine
    { ned := hNed
      post := PA.renew (by show s1.g.bo ≤ out; omega) (fun q hq => by cases hq) (EntReg.ofSure _ _ _)
        (fun r hr => by
          rcases hmem r hr with h | h
          · have := hNh r h; exact ⟨Or.inl (by omega), by omega⟩
          · have := hNt r h; exact ⟨Or.inl (by omega), by omega⟩)
        (by rw [lazyRegs_ofSure]; exact ndN)
        (fun r hr => by
          rcases hmem r hr with h | h
          · exact Pp.ncond r (by rw [lazyRegs_ofSure]; exact h)
          · rw [Pp.cond_old r (hNt r h).2]; exact Pq.ncond r (by rw [lazyRegs_ofSure]; exact h))
        (fun q hq => by cases hq) (fun _ _ ⟨q, hq, _⟩ => by cases hq)
        (by show (laxIn false (Need.pair nh nt) && true) = true; rw [td1]; rfl)
        ⟨td2, fun q hq => by cases hq⟩ ⟨td3, fun q hq => by cases hq⟩ (keysOK_ofSure _)
        (fun q hq => by cases hq)
        (fun r hr => by
          rcases hmem r hr with h | h
          · exact Pp.once r (by rw [lazyRegs_ofSure]; exact h)
          · exact Pp.defs r (hNt r h).2 (hNtH r h) (Pq.once r (by rw [lazyRegs_ofSure]; exact h)))
        (fun q hq => by cases hq) (fun q hq => by cases hq) (fun q hq => by cases hq)
        (fun hG => by
          obtain ⟨g3h, g3t, f13⟩ := hF3 hG
          obtain ⟨g4, f34⟩ := Pp.fam g3h
          have g4t := FamG.fly f34 g4.1 ⟨g3t.2.1, g3t.2.2⟩
            (fun r hr => by rw [lazyRegs_ofSure] at hr; exact (hNt r hr).2) (fun e he => by cases he)
          refine ⟨⟨g4.1, fun x hx => ?_, fun e he => by cases he⟩, f13.trans f34 (by omega)⟩
          rcases hx with hx | ⟨e, he, _⟩
          · rcases List.mem_append.1 hx with h | h
            · exact g4.2.1 x (Or.inl h)
            · exact g4t.2.1 x (Or.inl h)
          · cases he)
        (fun _ hT _ _ => hV hT)
      out_ge := by omega
      regs_ge := fun r hr => by
        rcases List.mem_append.1 hr with h | h
        · have := (hNh r h).1; omega
        · have := (hNt r h).1; omega
      soft_keys := fun x hx => Sp.soft_keys x (Sq.soft_keys x (by rw [so2]; exact hx))
      unused := fun x hx hxl hu => by
        have u2 := split_unused (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hx hxl hu
        have out2 : ∀ {X : Lazy LS}, x ∈ lazyRegs X → (s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → False := fun _ h =>
          h.elim (fun h => by omega) hxl
        have u3 := Sq.unused x (by omega) (fun hm => out2 hm (Ft.regs x hm).1) u2
        exact Sp.unused x (by omega) (fun hm => out2 hm (Fh.regs x hm).1) u3
      run := ?_ }
  obtain ⟨Fq, RUNq⟩ := Sq.run
  obtain ⟨Fp, RUNp⟩ := Sp.run
  obtain ⟨F, RUN2⟩ := run2 Fp Fq
  refine ⟨F, ?_⟩
  intro σ w v rs hv hW hNd hRA hLA
  cases v with
  | atom n => cases hv
  | cell a b =>
  have hv' : ((Rets.parts p a).bind fun u => (Rets.parts q b).map fun w => u ++ w).isSome = true := hv
  have hva : (p.parts a).isSome = true := by
    cases hp : p.parts a with
    | none => rw [hp] at hv'; cases hv'
    | some _ => rfl
  have hvb : (q.parts b).isSome = true := by
    cases hp : p.parts a with
    | none => rw [hp] at hv'; cases hv'
    | some _ =>
      cases hq : q.parts b with
      | none => rw [hp, hq] at hv'; cases hv'
      | some _ => rfl
  -- the world, the riders and the needs of the halves, in a state after `s1`
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s1.g.re := fun l hl => (hNd l hl).1
  have wold : ∀ (s' : GenSf TM) (X Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      WOld w s' (X :: Y :: rs.map (·.1)) := fun s' X Y hb hr hX hY => by
    refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
    obtain ⟨hyo, hyr⟩ := hW.frames y hy
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨hx0, hxl⟩ := hyr x hx
    refine ⟨by omega, fun l hl => ?_⟩
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl | hl
    · rw [hl]; intro hm
      rcases hX x hm with h | h
      · omega
      · exact hxl laz List.mem_cons_self h
    · rw [hl]; intro hm
      rcases hY x hm with h | h
      · omega
      · exact hxl laz List.mem_cons_self h
    · exact hxl l (List.mem_cons_of_mem _ hl)
  have needs : ∀ (s' : GenSf TM) (Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs Y, x < s'.g.re) → (∀ y ∈ entries (A 0) Y whole, y.o < s'.g.bo) →
      NeedsOK s' (Y :: rs.map (·.1)) := fun s' Y hb hr hY hYe l hl => by
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl
    · rw [hl]; exact ⟨hY, hYe⟩
    · obtain ⟨hr', he⟩ := hNd l hl
      exact ⟨fun x hx => by have := hr' x hx; omega, fun y hy => by have := he y hy; omega⟩
  have apart : ∀ (X Y : Lazy LS) (vx vy : Noun) (fx fy : Form),
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      (∀ x ∈ lazyRegs X, x ∉ lazyRegs Y) → RidersApart ((X, vx, fx) :: (Y, vy, fy) :: rs) :=
    fun X Y vx vy fx fy hX hY hXY =>
      List.pairwise_cons.2 ⟨fun c hc x hx hx' => by
          simp only [List.mem_cons] at hc
          rcases hc with hc | hc
          · rw [hc] at hx'
            exact hXY x hx hx'
          · rcases hX x hx with h | h
            · have := rlt c.1 (List.mem_map.2 ⟨c, hc, rfl⟩) x hx'; omega
            · exact (List.pairwise_cons.1 hRA).1 c hc x h hx',
        List.pairwise_cons.2 ⟨fun c hc x hx hx' => by
          rcases hY x hx with h | h
          · have := rlt c.1 (List.mem_map.2 ⟨c, hc, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 c hc x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
  have oldR : ∀ e ∈ ridersE rs ++ w.frames, e.o < s1.g.bo := fun e he => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨r, hr, hre⟩ := List.mem_flatMap.1 he
      obtain ⟨q', hq', ho', _⟩ := entries_o hre
      have := (hNd r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
      omega
    · exact (hW.frames e he).1
  -- the need of the parts of the tail, as a rider
  have ntR : ∀ x ∈ lazyRegs (ofSure (⟨nt, HoonSet.empty⟩ : Sure LS)), x ∈ flattenNeed nt := fun x hx => by
    rw [lazyRegs_ofSure] at hx; exact hx
  have ntO : ∀ x ∈ lazyRegs (ofSure (⟨nt, HoonSet.empty⟩ : Sure LS)), s1.g.re ≤ x ∨ x ∈ lazyRegs laz :=
    fun x hx => Or.inl (by have := (hNt x (ntR x hx)).1; omega)
  have hdO : ∀ x ∈ lazyRegs hed, s1.g.re ≤ x ∨ x ∈ lazyRegs laz := fun x hx => (Fh.regs x hx).1
  have tlO : ∀ x ∈ lazyRegs tel, s1.g.re ≤ x ∨ x ∈ lazyRegs laz := fun x hx => (Ft.regs x hx).1
  have hdN : ∀ x ∈ lazyRegs hed, x ∉ lazyRegs (ofSure (⟨nt, HoonSet.empty⟩ : Sure LS)) :=
    fun x hx hx' => hNtH x (ntR x hx') hx
  have N2h : NeedsOK s2 (hed :: rs.map (·.1)) :=
    needs s2 hed b12 r12 (fun x hx => (Fh.regs x hx).2) hltH
  have nltB : ∀ {s : GenSf TM} {t : Nat}, StOK s → (∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) →
      t < s.g.bo ∧ HoonMap.get s.sofp t = none := fun hs ⟨b, hb, _⟩ =>
    ⟨unpM_lt hs (by rw [hb]; rfl), hs.not_label (by rw [hb]; rfl)⟩
  obtain ⟨oLt, oNl⟩ := nltB ok2 oblk
  obtain ⟨otLt, otNl⟩ := nltB Pq.ok Pq.th_blk
  obtain ⟨_, outNl⟩ := nltB Pp.ok Pp.th_blk
  -- 1. the parts of the pair are the parts of its halves
  have st0 : RunS (gul := gul) w s4 (jmp0 out)
        (riders out ((ofSure ⟨Need.pair nh nt, HoonSet.empty⟩, Noun.cell a b, whole) :: rs)) =
      RunS (gul := gul) w s4 (jmp0 out) (riders out ((ofSure ⟨nh, HoonSet.empty⟩, a, whole) ::
        (ofSure ⟨nt, HoonSet.empty⟩, b, whole) :: rs)) := by
    refine RunS_reqEq (gul := gul) w (jmp0 out) ?_ ?_
    · rw [riders_cons, riders_cons, riders_cons]
      exact ReqEq.pair out nh nt a b whole (riders out rs)
    · rw [labs_riders (t := out) outNl, labs_riders (t := out) outNl]
      rfl
  -- 2. the head, the parts of the tail riding
  have st1 := RUNp w a ((ofSure ⟨nt, HoonSet.empty⟩, b, whole) :: rs) hva
    (wold s3 hed _ (by omega) (by omega) hdO ntO)
    (needs s3 _ (by omega) (by omega) (fun x hx => (hNt x (ntR x hx)).2) (fun y hy => by cases hy))
    (apart hed _ (A 0) b whole whole hdO ntO hdN)
    (fun y hy hs e he heq => by
      have he' : e ∈ ridersE rs ++ w.frames := he
      rw [tr23 y hy, oldX y (List.mem_append_left _ hy) (by have := oldR e he'; omega)] at hs
      cases hs)
  -- 3. the two needs change places
  have st2 := RunS_swapN (gul := gul) w Pq.ok (j := jmp0 ot) rfl otNl otLt Pq.th_soft
    (l1 := hed) (l2 := ofSure ⟨nt, HoonSet.empty⟩) kh (keysOK_ofSure _) ndh Pq.nodup
    (fun r hr => (PH3.regs r hr).2) (fun r hr => (Pq.regs r hr).2)
    (fun q hq => hPc _ _ (gh3 q hq)) (fun q hq => by cases hq) (fun _ _ b hb => by cases hb) rs
    (wold s3 hed _ (by omega) (by omega) hdO ntO)
    (fun l hl => needs s3 hed (by omega) (by omega) (fun x hx => (PH3.regs x hx).2)
      (fun y hy => (PH3.ent y hy).2.lt Pq.ok) l (List.mem_cons_of_mem _ hl))
    (apart hed _ a b Fp whole hdO ntO hdN) a Fp b whole
  -- 4. the tail, the head half riding
  have st3 := RUNq w b ((hed, a, Fp) :: rs) hvb (wold s2 tel hed b12 r12 tlO hdO) N2h
    (apart tel hed (A 0) a whole Fp tlO hdO (fun x hx hx' => dHT x hx' hx))
    (fun y hy hs e he heq => by
      have he' : e ∈ entries a hed Fp ++ (ridersE rs ++ w.frames) := by
        have h0 : ridersE ((hed, a, Fp) :: rs) = entries a hed Fp ++ ridersE rs := by simp [ridersE]
        rw [h0, List.append_assoc] at he; exact he
      rcases List.mem_append.1 he' with he1 | he1
      · obtain ⟨q', hq', ho', _⟩ := entries_o he1
        have h3 := aHT q' hq' y hy (ho'.trans heq)
        rw [ho', heq] at h3
        rw [h3] at hs; cases hs
      · rw [oldX y (List.mem_append_right _ hy) (by have := oldR e he1; omega)] at hs
        cases hs)
  -- 5. the halves change places again
  have st4 := RunS_swapN (gul := gul) w ok2 (j := jmp0 o) rfl oNl oLt Ft.th_soft
    (l1 := tel) (l2 := hed) kt kh ndt ndh
    (fun r hr => (Ft.regs r hr).2) (fun r hr => (Fh.regs r hr).2)
    (fun q hq => hPc _ _ (gt2 q hq)) (fun q hq => hPc _ _ (gh2 q hq))
    (fun a ha b hb heq => by have := aHT b hb a ha heq.symm; rw [heq]; exact this) rs
    (wold s2 tel hed b12 r12 tlO hdO)
    (fun l hl => N2h l (List.mem_cons_of_mem _ hl))
    (apart tel hed b a Fq Fp tlO hdO (fun x hx hx' => dHT x hx' hx)) b Fq a Fp
  -- 6. `+split`
  have st5 := RUN2 w a b rs hW hNd hRA hLA
  rw [st0, st1]
  rw [← riders_cons, ← riders_cons] at st2 st4
  refine (congrArg RunSpec.blur st2).trans (st3.trans ((congrArg RunSpec.blur st4).trans (congrArg RunSpec.blur st5)))

/-- **The law of `+spread`**, at every shape, in every class of needs with (PIECE). -/
theorem spread_law {E : GenSf TM → Req → Prop} (hE : EntClass E) (hPc : ∀ s q, E s q → PieceQ s q)
    (need : Bell → Option NeedOrd) (mine ret : Rets) :
    SpreadLaw (blT := blT) (blO := blO) (blG := blG) gul (Ents E) (EnvIf Ev need mine) ret := by
  induction ret with
  | one => exact spread_one hE need mine
  | pair p q ihp ihq => exact spread_pair hE hPc need mine ihp ihq

end Formalization.SkaModel.RunSpec
