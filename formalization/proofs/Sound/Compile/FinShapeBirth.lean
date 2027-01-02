import proofs.Sound.Compile.FinShapeSix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The walk at the birth of a soft entry

A direct call that is soft, and a deferred `%mean`, make an entry of the lazy need that is a soft label: on the side
of `+run` by `+soft-bond` (three blocks, the entry of `soft.gen` moved to the middle one, a fresh label that names
the whole subject of the callee, `(soft-name o 1 1)`), on the side of `+run-shape` by `+id`, `(~(put in sofs) i)`
and `+laze-ent-ne`.  The two entries are related by a block of ONE piece (`BlkE.soft`), and the renaming of the
soft calls `ρ.ms` grows by the pair of the identifier and the middle block.

* `softBond_inv`: what `+soft-bond` does to the state;
* `birth_rel`: the relation at a birth, the invariant under the grown renaming;
* `walk_qpast`: the formula of a call (or none, at `+safe-fol-fol`) and `+past`, with needs held meanwhile;
* `walk_callTail`: a call from the block of the call on: `+soft-bond` where the block is soft, the formula, the
  subject, `+copy`.  AT A SOFT CALL THE TWO WALKS DIFFER IN ORDER: `+run` makes the entry before the formula
  is run, `+run-shape` after it; the entry of `+run` is held (in the frame `K` of the formula's run) and the
  relation is made where `+run-shape` takes its identifier.

The piece of a birth is the callee's need, which must be a PIECE (`Pc`: normal and with no `%lax`).  `NormO` of
`BellOK` does not exclude `%lax`, so the case takes `hpcE`: a normal need of the table is a piece; on the driver's
environments that is the invariant `StOK` (`stOK_need`: no `%lax`), see `FinShapeSim.lean`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## Small facts -/

variable {mine : Rets}

theorem sofsHas_iff {s : LS} {o : Nat} : sofsHas s o = true ↔ o ∈ HoonSet.toList s := by
  unfold sofsHas
  exact List.contains_iff_mem

theorem sofsHas_put_self (s : LS) (i : Nat) : sofsHas (HoonSet.put s i) i = true :=
  sofsHas_iff.2 ((HoonSet.mem_put s i i).2 (Or.inl rfl))

theorem sofsHas_put_ne (s : LS) {i j : Nat} (h : j ≠ i) : sofsHas (HoonSet.put s i) j = sofsHas s j := by
  cases h1 : sofsHas s j with
  | true => exact sofsHas_iff.2 ((HoonSet.mem_put s i j).2 (Or.inr (sofsHas_iff.1 h1)))
  | false =>
    cases h2 : sofsHas (HoonSet.put s i) j with
    | false => rfl
    | true =>
      rcases (HoonSet.mem_put s i j).1 (sofsHas_iff.1 h2) with e | m
      · exact absurd e h
      · rw [sofsHas_iff.2 m] at h1
        cases h1

theorem sm_bind_inv {α β : Type} {m : SM LS α} {f : α → SM LS β} {st : Comp.RSt LS} {r : β × Comp.RSt LS}
    (h : (m >>= f) st = some r) : ∃ a st1, m st = some (a, st1) ∧ f a st1 = some r := by
  have h' : (m st).bind (fun p => f p.1 p.2) = some r := h
  cases hx : m st with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

/-- The renaming with one more pair of a soft identifier and the block of its bond. -/
def Rens.addMs (ρ : Rens) (i c : Nat) : Rens := ⟨ρ.mf, ρ.mo, fun a b => ρ.ms a b ∨ (a = i ∧ b = c)⟩

theorem Rens.le_addMs (ρ : Rens) (i c : Nat) : ρ.Le (ρ.addMs i c) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => Or.inl h⟩

theorem toList_empty : HoonSet.toList (HoonSet.empty : LS) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x => HoonSet.mem_empty x

theorem needToOrd_none : ∀ {x : Need}, needToOrd x = NeedOrd.none → x = Need.none
  | Need.none, _ => rfl
  | Need.this _, h => by simp [needToOrd] at h
  | Need.pair _ _, h => by simp [needToOrd] at h
  | Need.both _ _ _, h => by simp [needToOrd] at h
  | Need.lax _ _ _ _, h => by simp [needToOrd] at h

/-- The sure need of a birth asks for something, on the side of the shapes. -/
theorem ord_ne_of_sure {subNed : Need} (h : sureEmpty (⟨subNed, HoonSet.empty⟩ : Sure LS) = false) :
    needToOrd subNed ≠ NeedOrd.none := by
  intro e
  have := needToOrd_none e
  subst this
  cases h

/-- The invariant at a state with the same labels and a `soft.gen` that is closed at the top. -/
theorem StI.withTop {ρ : Rens} {rs : Comp.RSt LS} {st st' : GenSf TM} (h : StI ρ rs st) (hlab : LabOK st')
    (hbo : st.g.bo ≤ st'.g.bo) (htop : SoftTop st') : StI ρ rs st' :=
  ⟨hlab, h.fresh, h.mo1, h.mf1, fun a b hab => by have := h.mob a b hab; omega,
    fun a b hab => by have := h.mfb a b hab; omega, h.msb, htop⟩

/-! ## `+soft-bond` -/

/-- **`+soft-bond`**: three blocks `l`, `o`, `h`, the entry of `soft.gen` moved from the block of the call to `o`,
a fresh label `n` that names the whole subject of the callee at `o`, and the entry of that label. -/
theorem softBond_inv {nex nexA : NextL LS} {region : List Nat} {st st' : GenSf TM}
    (hrun : softBond nex region st = some (nexA, st')) :
    ∃ c l o h n, l = st.g.bo ∧ o = st.g.bo + 1 ∧ h = st.g.bo + 2 ∧ n = st.g.bo + 3 ∧
      HoonMap.get st.soft nex.th.there = some c ∧ st'.g.bo = st.g.bo + 4 ∧
      st'.sofp = HoonMap.put st.sofp n ⟨o, 1, 1⟩ ∧
      st'.soft = HoonMap.put (HoonMap.del st.soft nex.th.there) o { c with head := h, last := l } ∧
      nexA = ⟨⟨Sure.bunt, [⟨n, [], nex.laz.sure⟩]⟩, jmp0 h⟩ ∧ sureEmpty nex.laz.sure = false := by
  unfold softBond at hrun
  obtain ⟨l, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
  obtain ⟨hl, b1'⟩ := emit_inv f1
  have b1 : g1.bo = st.g.bo + 1 := b1'
  obtain ⟨o, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
  obtain ⟨ho', b2'⟩ := emit_inv f2
  have ho : o = g1.bo := ho'
  have b2 : g2.bo = g1.bo + 1 := b2'
  obtain ⟨h, s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
  obtain ⟨hh', b3'⟩ := emit_inv f3
  have hh : h = g2.bo := hh'
  have b3 : g3.bo = g2.bo + 1 := b3'
  obtain ⟨u, s4, e4, hrun⟩ := bind_some hrun
  obtain ⟨g4, f4, rfl⟩ := liftS_inv e4
  have b4 : g4.bo = g3.bo := setTag_inv f4
  obtain ⟨u2, s5, e5, hrun⟩ := bind_some hrun
  obtain ⟨c, hc, e5'⟩ := Option.map_eq_some_iff.1 e5
  cases e5'
  obtain ⟨n, s6, e6, hrun⟩ := bind_some hrun
  unfold softName at e6
  obtain ⟨n', s7, e7, e6⟩ := bind_some e6
  obtain ⟨g7, f7, rfl⟩ := liftS_inv e7
  obtain ⟨hn', b7'⟩ := oo_inv f7
  have hn : n' = g4.bo := hn'
  have b7 : g7.bo = g4.bo + 1 := b7'
  cases e6
  obtain ⟨e, s8, e8, hrun⟩ := bind_some hrun
  obtain ⟨g8, f8, rfl⟩ := liftS_inv e8
  have hg8 := liftO_state f8
  subst hg8
  cases hrun
  have hE : entNe (⟨n, [], nex.laz.sure⟩ : LazyEnt LS) = some e := by
    unfold liftO at f8
    cases hx : entNe (⟨n, [], nex.laz.sure⟩ : LazyEnt LS) with
    | none => rw [hx] at f8; cases f8
    | some y => rw [hx] at f8; cases f8; rfl
  unfold entNe at hE
  by_cases hse : sureEmpty nex.laz.sure = true
  · rw [ite_eq_left hse] at hE
    cases hE
  · rw [ite_eq_right hse] at hE
    cases hE
    refine ⟨c, l, o, h, n, hl, by omega, by omega, by omega, hc, ?_, rfl, rfl, rfl, by simpa using hse⟩
    show g8.bo = st.g.bo + 4
    omega

/-! ## The relation at a birth -/

/-- **The relation at a birth.**  The label `n` names a part of the call at `c`; its entry holds the callee's
need `subNed`, a piece.  `+run-shape` takes the identifier `rs.idg`, puts it into `sofs`, and makes the entry of
the same need: the two entries are related by a block of one piece, under the renaming grown by `(rs.idg, c)`. -/
theorem birth_rel {ρ : Rens} {rs : Comp.RSt LS} {st : GenSf TM} {n c : Nat} {subNed : Need} {pa : SoftPart}
    (hI : StI ρ rs st) (hsn : HoonMap.get st.sofp n = some pa) (hpa : pa.o = c)
    (hpc : Pc (needToOrd subNed)) (hne : needToOrd subNed ≠ NeedOrd.none) :
    StI (ρ.addMs rs.idg c) ⟨rs.idg + 1, HoonSet.put rs.sofs rs.idg⟩ st ∧
      RelB (HoonSet.put rs.sofs rs.idg) st.sofp (ρ.addMs rs.idg c)
        ⟨SureO.bunt, [⟨rs.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩
        ⟨Sure.bunt, [⟨n, [], ⟨subNed, HoonSet.empty⟩⟩]⟩ ∧
      LazeOK (rs.idg + 1) (⟨SureO.bunt, [⟨rs.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩ : Laze LS) ∧
      (∀ j, j < rs.idg → sofsHas (HoonSet.put rs.sofs rs.idg) j = sofsHas rs.sofs j) ∧
      lazeEntNe (⟨rs.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩ : LazeEnt LS) =
        some ⟨rs.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩ := by
  have hse : sureEmptyO (⟨needToOrd subNed, HoonSet.empty⟩ : SureO LS) = false := by
    simp [sureEmptyO, hne]
  refine ⟨⟨hI.lab, fun j hj => ?_, hI.mo1, hI.mf1, fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_,
    hI.top⟩, ?_, ⟨(lazeOK_none (rs.idg + 1)).sure, fun e he => ?_, fun e1 h1 e2 h2 _ => ?_⟩,
    fun j hj => sofsHas_put_ne _ (by omega), ?_⟩
  · show sofsHas (HoonSet.put rs.sofs rs.idg) j = false
    have hj' : rs.idg + 1 ≤ j := hj
    rw [sofsHas_put_ne _ (by omega)]
    exact hI.fresh j (by omega)
  · have := hI.mob a b hab
    exact ⟨by show a < rs.idg + 1; omega, this.2⟩
  · have := hI.mfb a b hab
    exact ⟨by show a < rs.idg + 1; omega, this.2⟩
  · have hab' : ρ.ms a b ∨ (a = rs.idg ∧ b = c) := hab
    show a < rs.idg + 1
    rcases hab' with h | h
    · have := hI.msb a b h
      omega
    · omega
  · refine relB_bunt (BlkE.soft (⟨rs.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩ : LazeEnt LS)
      [(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] c (sofsHas_put_self _ _) (List.cons_ne_nil _ _)
      (Or.inr ⟨rfl, rfl⟩) (fun y hy => ?_) ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩ ?_ (fun y => ?_)
      (fun a ha => absurd ha (HoonSet.mem_empty a)) (fun y hy => ?_) BlkE.nil)
    · rw [List.mem_singleton.1 hy]
      exact ⟨⟨pa, hsn, hpa⟩, F2.nil⟩
    · have hy' : y ∈ [needToOrd subNed] := hy
      rw [List.mem_singleton.1 hy']
      exact hpc
    · show needToOrd subNed = uniOrd (needToOrd subNed) NeedOrd.none
      exact (uni_none_r _).symm
    · constructor
      · intro h
        exact absurd h (HoonSet.mem_empty y)
      · rintro ⟨z, hz, hy⟩
        rw [List.mem_singleton.1 hz] at hy
        exact absurd hy (HoonSet.mem_empty y)
    · rw [List.mem_singleton.1 hy]
      exact ⟨Or.inr toList_empty, fun u hu => absurd hu (HoonSet.mem_empty u)⟩
  · rw [List.mem_singleton.1 he]
    exact ⟨⟨Pc.norm hpc, HoonSet.mem_empty 0⟩, hse, Nat.lt_succ_self _⟩
  · rw [List.mem_singleton.1 h1, List.mem_singleton.1 h2]
  · unfold lazeEntNe
    rw [ite_eq_right (by rw [hse]; exact Bool.false_ne_true)]

/-- A fresh label with its entry in front of entries that are owned. -/
theorem own_cons_fresh {sofp : TM SoftPart} {K : List (LazyEnt LS)} {e : LazyEnt LS} {pp : SoftPart}
    (hO : Own sofp K) (hK : ∀ k ∈ K, k.o ≠ e.o) : Own (HoonMap.put sofp e.o pp) ([e] ++ K) := by
  intro lb p hp
  rw [HoonMap.get_put] at hp
  show ((e.o :: K.map (·.o)).count lb) ≤ 1
  rw [List.count_cons]
  by_cases h : lb = e.o
  · have hz : (K.map (·.o)).count lb = 0 := List.count_eq_zero_of_not_mem (fun hm => by
      obtain ⟨k, hk, ek⟩ := List.mem_map.1 hm
      exact hK k hk (ek.trans h))
    rw [hz]
    split <;> omega
  · rw [ite_eq_right h] at hp
    have := hO lb p hp
    have hb : (e.o == lb) = false := by
      simp
      exact fun e' => h e'.symm
    rw [hb]
    simpa using this

/-! ## The formula of a call, `+past`, and the tail of a call -/

set_option maxHeartbeats 1600000 in
/-- **The formula of a call (none at `+safe-fol-fol`) and `+past`**, with the needs `K'` held meanwhile. -/
theorem walk_qpast {senv : ShapeEnv} {env : CallEnv} {p : Nomm}
    {rqS : GoalS LS → SM LS (Laze LS)} {rq : CGoalL LS → List Nat → CMS TM (NextL LS)} (hQ : WalkF mine rqS rq)
    (hcp : hinted env.cod p = hinted senv.pure p) (hp' : ∃ b, hinted senv.pure p = some b)
    {th : Jmp} {region : List Nat} {rs : Comp.RSt LS} {sB s2 : GenSf TM} {ρ : Rens} {K' : List (LazyEnt LS)}
    {sff : Bool} {nexFol nexFol' : NextL LS} {g3 : Comp.Gen TM}
    (hI : StI ρ rs sB) (hO : Own sB.sofp K') (hK : ∀ k ∈ K', k.o < sB.g.bo) (hth : ThOK sB th.there)
    (e2 : (if sff = true then pure ⟨Lazy.ofSure Sure.bunt, th⟩
      else rq (CGoalL.next (Lazy.ofSure Sure.bunt) th) region : CMS TM (NextL LS)) sB = some (nexFol, s2))
    (eP3 : pastL env.cod nexFol p region s2.g = some (nexFol', g3)) :
    ∃ lf0 rs1 lf rs2 ρ2,
      (if sff = true then pure noneL else rqS (GoalS.next noneL) : SM LS (Laze LS)) rs = some (lf0, rs1) ∧
      lazePast senv lf0 p rs1 = some (lf, rs2) ∧ ρ.Le ρ2 ∧ RelB rs2.sofs s2.sofp ρ2 lf nexFol'.laz ∧
      StI ρ2 rs2 ({ s2 with g := g3 } : GenSf TM) ∧ LazeOK rs2.idg lf ∧
      (∀ x ∈ nexFol'.laz.ents, x.o < g3.bo ∧ sureEmpty x.sure = false) ∧
      Own s2.sofp (nexFol'.laz.ents ++ K') ∧ sB.g.bo ≤ g3.bo ∧ rs.idg ≤ rs2.idg ∧
      (∀ k ∈ K', HoonMap.get s2.sofp k.o = HoonMap.get sB.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs2.sofs i = sofsHas rs.sofs i) ∧
      ThOK ({ s2 with g := g3 } : GenSf TM) nexFol'.th.there := by
  have first : ∃ lf0 rs1 ρ1,
      (if sff = true then pure noneL else rqS (GoalS.next noneL) : SM LS (Laze LS)) rs = some (lf0, rs1) ∧
      ρ.Le ρ1 ∧ RelB rs1.sofs s2.sofp ρ1 lf0 nexFol.laz ∧ StI ρ1 rs1 s2 ∧ LazeOK rs1.idg lf0 ∧
      (∀ x ∈ nexFol.laz.ents, x.o < s2.g.bo ∧ sureEmpty x.sure = false) ∧ Own s2.sofp (nexFol.laz.ents ++ K') ∧
      sB.g.bo ≤ s2.g.bo ∧ rs.idg ≤ rs1.idg ∧ (∀ k ∈ K', HoonMap.get s2.sofp k.o = HoonMap.get sB.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs1.sofs i = sofsHas rs.sofs i) ∧ ThOK s2 nexFol.th.there := by
    cases sff with
    | true =>
      rw [ite_eq_left rfl] at e2
      have e2' : some ((⟨Lazy.ofSure Sure.bunt, th⟩ : NextL LS), sB) = some (nexFol, s2) := e2
      cases e2'
      exact ⟨noneL, rs, ρ, by rw [ite_eq_left rfl]; rfl, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI, lazeOK_none _,
        fun x hx => absurd hx List.not_mem_nil, hO, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl,
        fun _ _ => rfl, hth⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at e2
      obtain ⟨l2, rs1, ρ1, eS2, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩ :=
        hQ (GoalS.next noneL) (CGoalL.next (Lazy.ofSure Sure.bunt) th) region rs sB s2 ρ nexFol K'
          (GoalR.next _ (relB_bunt BlkE.nil)) (lazeOK_none _) hI (fun e he => absurd he List.not_mem_nil) hO hK
          (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact hth) e2
      exact ⟨l2, rs1, ρ1, by rw [ite_eq_right Bool.false_ne_true]; exact eS2, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1,
        sf1, th1⟩
  obtain ⟨lf0, rs1, ρ1, eQ, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩ := first
  obtain ⟨l2', rs2, ρ2, pre3, eS3, le3, R3, I3, sof3, id3, bo3, ents3, hpre3, thP3⟩ :=
    past_step (senv := senv) I1 R1 hcp eP3
  have ok3 : LazeOK rs2.idg l2' := (SR.got (lazePast_ret ok1 hp') eS3).2.1
  have new3 : ∀ e ∈ pre3, HoonMap.get s2.sofp e.o = Option.none := fun e he => by
    rw [(hpre3 e he).1]; exact labOK_none I1.lab _ (Nat.le_refl _)
  refine ⟨lf0, rs1, l2', rs2, ρ2, eQ, eS3, le1.trans le3, R3, I3, ok3, fun e he => ?_, ?_, by omega, by omega, K1,
    fun i hi => by rw [sof3]; exact sf1 i hi, thP3 th1⟩
  · rw [ents3] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b, c⟩ := hpre3 e he
      exact ⟨by omega, c⟩
    · have := fr1 e he
      exact ⟨by omega, this.2⟩
  · intro lb p hs
    have c0 := pre_count0 new3 hs
    have := O1 lb p hs
    rw [ents3]
    simp only [List.map_append, List.count_append] at this ⊢
    omega

set_option maxHeartbeats 3200000 in
/-- **A call from its block on.**  `cb` is the block of the call, `sof` says whether `soft.gen` has an entry there.
Not soft: the formula, `+past`, the subject for the callee's need, `+copy`.  Soft: `+soft-bond` first; the entry
of its label is held while the formula is run, and is related to the entry that `+run-shape` makes after the
formula (`birth_rel`). -/
theorem walk_callTail {senv : ShapeEnv} {env : CallEnv} {p q : Nomm}
    {rpS rqS : GoalS LS → SM LS (Laze LS)} {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hP : WalkF mine rpS rp) (hQ : WalkF mine rqS rq)
    (hcp : hinted env.cod p = hinted senv.pure p) (hp' : ∃ b, hinted senv.pure p = some b)
    {cb : Nat} {subNed : Need} {sof : Bool} {region : List Nat} {rs : Comp.RSt LS} {sC st' : GenSf TM} {ρ : Rens}
    {nex : NextL LS} {K : List (LazyEnt LS)}
    (hI : StI ρ rs sC) (hO : Own sC.sofp K) (hK : ∀ k ∈ K, k.o < sC.g.bo) (hcb : ThOK sC cb)
    (hsf : sC.isSoft cb = sof) (hpc : Pc (needToOrd subNed))
    (hrun : (do
      let nexArg ← withSoft fun sf => if sf cb then softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
        else pure ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩
      let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
      let nexFol ← liftS (pastL env.cod nexFol p region)
      let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
      copyLS nexSub nexFol.laz : CMS TM (NextL LS)) sC = some (nex, st')) :
    ∃ lf0 rs1 lf rs2 l rs' ρ',
      (if safeFolFol q = true then pure noneL else rqS (GoalS.next noneL) : SM LS (Laze LS)) rs = some (lf0, rs1) ∧
      lazePast senv lf0 p rs1 = some (lf, rs2) ∧
      (if sof = true then
          (rpS (GoalS.next ⟨SureO.bunt, [⟨rs2.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩) >>= fun ls =>
            lazeCopyM ls lf) ⟨rs2.idg + 1, HoonSet.put rs2.sofs rs2.idg⟩
        else (rpS (GoalS.next (nedL (needToOrd subNed))) >>= fun ls => lazeCopyM ls lf) rs2) = some (l, rs') ∧
      (sof = true → needToOrd subNed ≠ NeedOrd.none) ∧
      ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ sC.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get sC.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨nexArg, sD, e1, hrun1⟩ := bind_some hrun
  clear hrun
  have e1' : (if sC.isSoft cb = true then softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
      else pure ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : CMS TM (NextL LS)) sC = some (nexArg, sD) := e1
  obtain ⟨nexFol, s2, e2, hrun2⟩ := bind_some hrun1
  clear hrun1
  obtain ⟨nexFol', s3, e3, hrun3⟩ := bind_some hrun2
  clear hrun2
  obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
  rw [hsf] at e1'
  cases sof with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at e1'
    have e1'' : some ((⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : NextL LS), sC) = some (nexArg, sD) := e1'
    cases e1''
    obtain ⟨lf0, rs1, lf, rs2, ρ2, eQ, eP, le2, R3, I3, ok3, fr3, O3, bo3, id3, K3, sf3, th3⟩ :=
      walk_qpast hQ hcp hp' hI hO hK hcb e2 eP3
    obtain ⟨l, rs', ρ', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
      walk_last (rs := rs2) (s := ({ s2 with g := g3 } : GenSf TM)) (K := K) hP
        (gS1 := GoalS.next (nedL (needToOrd subNed)))
        (gL1 := CGoalL.next (Lazy.ofSure ⟨subNed, HoonSet.empty⟩) nexFol'.th)
        (GoalR.next _ (relB_sure rfl (fun _ => Iff.rfl) rfl)) (lazeOK_ned _ (Pc.norm hpc))
        (fun e he => absurd he List.not_mem_nil) R3 ok3 I3 fr3 O3
        (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
        (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th3) hrun3
    have boL' : g3.bo ≤ st'.g.bo := boL
    refine ⟨lf0, rs1, lf, rs2, l, rs', ρ', eQ, eP, ?_, fun h => (by cases h), le2.trans leL, RL, IL, frL, OL,
      by omega, by omega, fun k hk => (KL k hk).trans (K3 k hk),
      fun i hi => (sfL i (by omega)).trans (sf3 i hi), thL⟩
    rw [ite_eq_right Bool.false_ne_true]
    exact eL
  | true =>
    rw [ite_eq_left rfl] at e1'
    obtain ⟨c, l0, o, h, n, rfl, ho, hh, hn, hc, bD, spD, soD, rfl, hse⟩ := softBond_inv e1'
    have hne := ord_ne_of_sure hse
    have bD' : sD.g.bo = sC.g.bo + 4 := bD
    have ID : StI ρ rs sD := by
      refine hI.withTop (fun lb q hq => ?_) (by omega) (fun x hx => ?_)
      · rw [spD, HoonMap.get_put] at hq
        show lb < sD.g.bo
        by_cases e : lb = n
        · omega
        · rw [ite_eq_right e] at hq
          have := hI.lab lb q hq
          omega
      · have hx' : sD.g.bo ≤ x := hx
        rw [soD, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_del]
        have hcb' : cb < sC.g.bo := hcb.1
        rw [ite_eq_right (by show ¬ x = cb; omega)]
        exact hI.top x (by omega)
    have OD : Own sD.sofp ([(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] ++ K) := by
      rw [spD]
      exact own_cons_fresh (e := ⟨n, [], ⟨subNed, HoonSet.empty⟩⟩) hO (fun k hk => by
        have := hK k hk
        show k.o ≠ n
        omega)
    have hKD : ∀ k ∈ [(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] ++ K, k.o < sD.g.bo := fun k hk => by
      rcases List.mem_append.1 hk with hk | hk
      · rw [List.mem_singleton.1 hk]
        show n < sD.g.bo
        omega
      · have := hK k hk
        omega
    have thD : ThOK sD h := ⟨by omega, by
      rw [spD, HoonMap.get_put, ite_eq_right (by omega)]
      exact labOK_none hI.lab _ (by omega)⟩
    have KD : ∀ k ∈ K, HoonMap.get sD.sofp k.o = HoonMap.get sC.sofp k.o := fun k hk => by
      have := hK k hk
      rw [spD, HoonMap.get_put, ite_eq_right (by omega)]
    have hsnD : HoonMap.get sD.sofp n = some ⟨o, 1, 1⟩ := by
      rw [spD, HoonMap.get_put, ite_eq_left rfl]
    obtain ⟨lf0, rs1, lf, rs2, ρ2, eQ, eP, le2, R3, I3, ok3, fr3, O3, bo3, id3, K3, sf3, th3⟩ :=
      walk_qpast hQ hcp hp' ID OD hKD thD e2 eP3
    have bo3' : sD.g.bo ≤ g3.bo := bo3
    have hsn3 : HoonMap.get ({ s2 with g := g3 } : GenSf TM).sofp n = some ⟨o, 1, 1⟩ :=
      (K3 ⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ (List.mem_append_left _ (List.mem_singleton.2 rfl))).trans hsnD
    obtain ⟨Ib, Rb, okb, sfb, -⟩ := birth_rel (c := o) I3 hsn3 rfl hpc hne
    have R3' : RelB (HoonSet.put rs2.sofs rs2.idg) s2.sofp (ρ2.addMs rs2.idg o) lf nexFol'.laz :=
      R3.move (Rens.le_addMs _ _ _) (fun x hx => sfb x.o (ok3.ent x hx).2.2) (fun _ _ => rfl)
    have O3' : Own s2.sofp ([(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] ++ (nexFol'.laz.ents ++ K)) :=
      O3.sub fun lb => by
        simp only [List.map_append, List.count_append]
        omega
    obtain ⟨l, rs', ρ', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
      walk_last (rs := ⟨rs2.idg + 1, HoonSet.put rs2.sofs rs2.idg⟩) (s := ({ s2 with g := g3 } : GenSf TM))
        (K := K) hP
        (gS1 := GoalS.next ⟨SureO.bunt, [⟨rs2.idg, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩)
        (gL1 := CGoalL.next ⟨Sure.bunt, [⟨n, [], ⟨subNed, HoonSet.empty⟩⟩]⟩ nexFol'.th)
        (GoalR.next _ Rb) okb
        (fun x hx => by
          have hx' : x ∈ [(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] := hx
          rw [List.mem_singleton.1 hx']
          exact ⟨by show n < g3.bo; omega, hse⟩)
        R3' (ok3.mono (Nat.le_succ _)) Ib fr3 O3'
        (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
        (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th3) hrun3
    have boL' : g3.bo ≤ st'.g.bo := boL
    have idL' : rs2.idg + 1 ≤ rs'.idg := idL
    refine ⟨lf0, rs1, lf, rs2, l, rs', ρ', eQ, eP, ?_, fun _ => hne,
      le2.trans ((Rens.le_addMs _ _ _).trans leL), RL, IL, frL, OL, by omega, by omega,
      fun k hk => (KL k hk).trans ((K3 k (List.mem_append_right _ hk)).trans (KD k hk)),
      fun i hi => (sfL i (by show i < rs2.idg + 1; omega)).trans ((sfb i (by omega)).trans (sf3 i hi)), thL⟩
    rw [ite_eq_left rfl]
    exact eL

/-! ## The direct call -/

/-- The test of `drop` on the goal of `+run-shape`. -/
def dropG : GoalS LS → Bool
  | GoalS.next l => noneEq l
  | _ => false

/-- The side of `+run-shape` at a direct call whose product is dropped. -/
theorem shape_callDrop {senv : ShapeEnv} {p q : Nomm} {b : Bell} {k : Option Noun} {ka : SiteK}
    {gS : GoalS LS} {rs rs1 rs2 rs' : Comp.RSt LS} {lf0 lf l : Laze LS} {pu : Bool}
    (hpu : senv.pure b = some pu) (hdrop : (pu && dropG gS) = true)
    (eQ : (if safeFolFol q = true then pure noneL else runShape senv q (GoalS.next noneL) :
      SM LS (Laze LS)) rs = some (lf0, rs1))
    (eP : lazePast senv lf0 p rs1 = some (lf, rs2))
    (eL : (runShape senv p (GoalS.next noneL) >>= fun ls => lazeCopyM ls lf) rs2 = some (l, rs')) :
    runShape senv (Nomm.n2 p q (some (b, k, ka))) gS rs = some (l, rs') := by
  cases gS with
  | next l0 =>
    have hd : (pu && noneEq l0) = true := hdrop
    rcases k with _ | (a | ⟨x, y⟩) <;>
    (rw [runShape.eq_def]
     dsimp only
     refine sm_bind (a := pu) (st1 := rs) (by rw [hpu]; rfl) ?_
     refine sm_bind eQ (sm_bind eP ?_)
     rw [hd, ite_eq_left rfl]
     exact eL)
  | pick => simp [dropG] at hdrop
  | done => simp [dropG] at hdrop

set_option maxHeartbeats 3200000 in
/-- The side of `+run-shape` at a direct call that is made, from its pieces. -/
theorem shape_call {senv : ShapeEnv} {p q : Nomm} {b : Bell} {k : Option Noun} {ka : SiteK}
    {gS : GoalS LS} {rs rs1 rs2 rs' : Comp.RSt LS} {lf0 lf l : Laze LS} {pu sofS : Bool} {ned : NeedOrd}
    (hpu : senv.pure b = some pu) (hdrop : (pu && dropG gS) = false)
    (eQ : (if safeFolFol q = true then pure noneL else runShape senv q (GoalS.next noneL) :
      SM LS (Laze LS)) rs = some (lf0, rs1))
    (eP : lazePast senv lf0 p rs1 = some (lf, rs2))
    (hned : memoNeed k (senv.need b) = some ned)
    (hsoft : softTest senv p q b k ka ned (if senv.jet b then NeedOrd.none else senv.sure b) = some sofS)
    (hne : sofS = true → ned ≠ NeedOrd.none)
    (eL : (if sofS = true then
          (runShape senv p (GoalS.next ⟨SureO.bunt, [⟨rs2.idg, [], ⟨ned, HoonSet.empty⟩⟩]⟩) >>= fun ls =>
            lazeCopyM ls lf) ⟨rs2.idg + 1, HoonSet.put rs2.sofs rs2.idg⟩
        else (runShape senv p (GoalS.next (nedL ned)) >>= fun ls => lazeCopyM ls lf) rs2) = some (l, rs')) :
    runShape senv (Nomm.n2 p q (some (b, k, ka))) gS rs = some (l, rs') := by
  cases gS <;> rcases k with _ | (a | ⟨x, y⟩) <;>
  (simp only [dropG] at hdrop
   rw [runShape.eq_def]
   dsimp only
   refine sm_bind (a := pu) (st1 := rs) (by rw [hpu]; rfl) ?_
   refine sm_bind eQ (sm_bind eP ?_)
   rw [hdrop, ite_eq_right Bool.false_ne_true]
   cases sofS with
   | false =>
     rw [ite_eq_right Bool.false_ne_true] at eL
     obtain ⟨ls, rs3, eLs, eC⟩ := sm_bind_inv eL
     refine sm_bind ?_ eC
     refine sm_bind (a := ned) (st1 := rs2) ?_ ?_
     · first
         | (cases hned; rfl)
         | (have h' : senv.need b = some ned := hned
            show shLiftS (senv.need b) rs2 = some (ned, rs2)
            rw [h']; rfl)
     · refine sm_bind (a := false) (st1 := rs2) (by rw [hsoft]; rfl) ?_
       exact eLs
   | true =>
     rw [ite_eq_left rfl] at eL
     obtain ⟨ls, rs3, eLs, eC⟩ := sm_bind_inv eL
     refine sm_bind ?_ eC
     refine sm_bind (a := ned) (st1 := rs2) ?_ ?_
     · first
         | (cases hned; rfl)
         | (have h' : senv.need b = some ned := hned
            show shLiftS (senv.need b) rs2 = some (ned, rs2)
            rw [h']; rfl)
     · refine sm_bind (a := true) (st1 := rs2) (by rw [hsoft]; rfl) ?_
       have hE : lazeEntNe (⟨rs2.idg, [], ⟨ned, HoonSet.empty⟩⟩ : LazeEnt LS) =
           some ⟨rs2.idg, [], ⟨ned, HoonSet.empty⟩⟩ := by
         unfold lazeEntNe
         rw [ite_eq_right (by simp [sureEmptyO, hne rfl])]
       refine sm_bind (a := rs2.idg) (st1 := ⟨rs2.idg + 1, rs2.sofs⟩) rfl ?_
       refine sm_bind (a := ()) (st1 := ⟨rs2.idg + 1, HoonSet.put rs2.sofs rs2.idg⟩) rfl ?_
       refine sm_bind (a := ⟨rs2.idg, [], ⟨ned, HoonSet.empty⟩⟩)
         (st1 := ⟨rs2.idg + 1, HoonSet.put rs2.sofs rs2.idg⟩) (by rw [hE]; rfl) ?_
       exact eLs)

/-- **`+soft-new` at a block just made**, or nothing: the invariant stays, and `soft.gen` has an entry at the
block exactly when the call is soft. -/
theorem softNew_step {ρ : Rens} {rs : Comp.RSt LS} {s sC : GenSf TM} {o cb : Nat} {sof : Bool} {m : CMS TM Unit}
    (hI : StI ρ rs s) (ho : o < s.g.bo) (hsoft0 : HoonMap.get s.soft o = Option.none)
    (e6 : (if sof = true then (m >>= fun _ => (pure o : CMS TM Nat)) else pure o : CMS TM Nat) s = some (cb, sC))
    (hm : ∀ s' : GenSf TM, ∃ c, m s' = some ((), { s' with soft := HoonMap.put s'.soft o c })) :
    cb = o ∧ StI ρ rs sC ∧ sC.sofp = s.sofp ∧ sC.g = s.g ∧ sC.isSoft o = sof := by
  cases sof with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at e6
    have e6' : some (o, s) = some (cb, sC) := e6
    cases e6'
    exact ⟨rfl, hI, rfl, rfl, by show (HoonMap.get s.soft o).isSome = false; rw [hsoft0]; rfl⟩
  | true =>
    rw [ite_eq_left rfl] at e6
    obtain ⟨u, s6, e, e6r⟩ := bind_some e6
    obtain ⟨c, hc⟩ := hm s
    rw [hc] at e
    cases e
    have e6' : some (o, ({ s with soft := HoonMap.put s.soft o c } : GenSf TM)) = some (cb, sC) := e6r
    cases e6'
    refine ⟨rfl, hI.withTop hI.lab (Nat.le_refl _) (fun x hx => ?_), rfl, rfl, ?_⟩
    · have hx' : s.g.bo ≤ x := hx
      show HoonMap.get (HoonMap.put s.soft o c) x = Option.none
      rw [HoonMap.get_put, ite_eq_right (by omega)]
      exact hI.top x hx'
    · show (HoonMap.get (HoonMap.put s.soft o c) o).isSome = true
      rw [HoonMap.get_put, ite_eq_left rfl]
      rfl

set_option maxHeartbeats 1600000 in
/-- **The block of a call that returns**: `+simple-next`, `+kerf` of the goal's need, the block, `+soft-new`
where the call is soft. -/
theorem callBlock_step {gS : GoalS LS} {gL : CGoalL LS} {ρ : Rens} {rs : Comp.RSt LS} {s0 s2 sC : GenSf TM}
    {K : List (LazyEnt LS)} {next : NextL LS} {g1 g5 : Comp.Gen TM} {out pro o cb : Nat} {blob : Blob} {sof : Bool}
    {m : CMS TM Unit}
    (hG : GoalR rs.sofs s0.sofp ρ gS gL) (hI : StI ρ rs s0) (hO : Own s0.sofp (gEnts gL ++ K))
    (hK : ∀ k ∈ K, k.o < s0.g.bo) (hth : ∀ lb ∈ gTh gL, ThOK s0 lb)
    (eS : simpleNextM mine gL s0.g = some (next, g1))
    (e2 : kerfS next ({ s0 with g := g1 } : GenSf TM) = some ((out, pro), s2))
    (f5 : emit blob s2.g = some (o, g5))
    (e6 : (if sof = true then (m >>= fun _ => (pure o : CMS TM Nat)) else pure o : CMS TM Nat)
      ({ s2 with g := g5 } : GenSf TM) = some (cb, sC))
    (hm : ∀ s' : GenSf TM, ∃ c, m s' = some ((), { s' with soft := HoonMap.put s'.soft o c })) :
    StI ρ rs sC ∧ Own sC.sofp K ∧ (∀ k ∈ K, k.o < sC.g.bo) ∧ ThOK sC cb ∧ sC.isSoft cb = sof ∧
      s0.g.bo ≤ sC.g.bo ∧ ∀ k ∈ K, HoonMap.get sC.sofp k.o = HoonMap.get s0.sofp k.o := by
  obtain ⟨R, b1, en, tb, tn⟩ := simple_stepM hG (labOK_none hI.lab) hth eS
  have IA : StI ρ rs ({ s0 with g := g1 } : GenSf TM) := hI.gen b1
  obtain ⟨F, -, -, -, ks⟩ := kerfS_frm IA.lab e2
  have hO' : Own s0.sofp (next.laz.ents ++ K) := by rw [en]; exact hO
  obtain ⟨I1, O1, K1⟩ := eat_step F ks IA hO' (fun k hk => by have := hK k hk; show k.o < g1.bo; omega)
  have fb : g1.bo ≤ s2.g.bo := F.bo
  obtain ⟨ho, b5'⟩ := emit_inv f5
  have b5 : g5.bo = s2.g.bo + 1 := b5'
  obtain ⟨rfl, IC, sp, sg, hsf⟩ := softNew_step (I1.gen (g' := g5) (by omega))
    (by show o < g5.bo; omega) (by rw [ho]; exact I1.top _ (Nat.le_refl _)) e6 hm
  have sg' : sC.g.bo = g5.bo := by rw [sg]
  have sp' : sC.sofp = s2.sofp := sp
  refine ⟨IC, by rw [sp']; exact O1, fun k hk => by have := hK k hk; omega, ⟨by omega, ?_⟩, hsf, by omega,
    fun k hk => by rw [sp']; exact K1 k hk⟩
  rw [sp', ho]
  exact labOK_none I1.lab _ (Nat.le_refl _)

/-- `+callee-rets` reads the table and leaves the state. -/
theorem liftO_same {α : Type} {o : Option α} {x : α} {s s' : GenSf TM}
    (h : liftS (liftO o) s = some (x, s')) : s' = s := by
  obtain ⟨g1, e, rfl⟩ := liftS_inv h
  cases o with
  | none => cases e
  | some y =>
    have e' : some (y, s.g) = some (x, g1) := e
    cases e'
    rfl

/-- **`+spread` eats the need of the goal.**  The need is split along the shape of the callee as that of a cell is
(`+split`), the tail first with the need of the head held, and each part goes to one register by `+kerf`.  Nothing
of the need is left: the invariant of the two states stays, and the needs `K` held meanwhile keep their labels. -/
theorem spread_step : ∀ (ret : Rets) {ρ : Rens} {rs : Comp.RSt LS} {nex : NextL LS} {l : Laze LS}
    {st st' : GenSf TM} {K : List (LazyEnt LS)} {regs : List Nat} {out : Nat},
    RelB rs.sofs st.sofp ρ l nex.laz → LazeOK rs.idg l → StI ρ rs st →
    (∀ x ∈ nex.laz.ents, x.o < st.g.bo ∧ sureEmpty x.sure = false) →
    Own st.sofp (nex.laz.ents ++ K) → (∀ k ∈ K, k.o < st.g.bo) →
    spreadS nex ret st = some ((regs, out), st') →
    StI ρ rs st' ∧ Own st'.sofp K ∧ st.g.bo ≤ st'.g.bo ∧
      ∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o
  | Rets.one, ρ, rs, nex, l, st, st', K, regs, out, R, ok, hI, hfr, hO, hK, hrun => by
    unfold spreadS at hrun
    obtain ⟨⟨o, r⟩, s1, e1, hrun⟩ := bind_some hrun
    have h' : some ((([r], o) : List Nat × Nat), s1) = some ((regs, out), st') := hrun
    cases h'
    obtain ⟨F, -, -, -, ks⟩ := kerfS_frm hI.lab e1
    obtain ⟨I1, O1, K1⟩ := eat_step F ks hI hO hK
    exact ⟨I1, O1, F.bo, K1⟩
  | Rets.pair p q, ρ, rs, nex, l, st, st', K, regs, out, R, ok, hI, hfr, hO, hK, hrun => by
    unfold spreadS at hrun
    obtain ⟨⟨hed, tel, o⟩, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨⟨rt, ot⟩, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨⟨rh, oh⟩, s3, e3, hrun⟩ := bind_some hrun
    have h' : some (((rh ++ rt, oh) : List Nat × Nat), s3) = some ((regs, out), st') := hrun
    cases h'
    -- `+split`, as in the case of a cell
    have hso1 := splitLS_so _ _ _ _ e1
    unfold splitLS at e1
    obtain ⟨o', sA, eE, e1⟩ := bind_some e1
    obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
    obtain ⟨⟨h, t⟩, sB, eL, e1⟩ := bind_some e1
    have e1' : some ((h, t, o'), sB) = some ((hed, tel, o), s1) := e1
    cases e1'
    obtain ⟨rfl, hbA⟩ := emit_inv eEm
    have labA : LabOK ({ st with g := gA } : GenSf TM) := fun lb q hq => by
      have := hI.lab lb q hq
      show lb < gA.bo
      omega
    have frA : ∀ x ∈ nex.laz.ents, x.o < ({ st with g := gA } : GenSf TM).g.bo := fun x hx => by
      have := (hfr x hx).1
      show x.o < gA.bo
      omega
    have hKA : ∀ k ∈ K, k.o < ({ st with g := gA } : GenSf TM).g.bo := fun k hk => by
      have := hK k hk
      show k.o < gA.bo
      omega
    obtain ⟨ld, lr, eSp, Rd, Rr, F, frS⟩ := split_rel (st := ({ st with g := gA } : GenSf TM)) R labA frA
      (own_pairwise _ hO.left) eL
    obtain ⟨OS, KS, neS⟩ := split_own (K := K) labA frA (blkE_pc R.ents) F hO hKA eL
    obtain ⟨a, b, es', oka, okb, -, -⟩ := lazeSplit_ret ok
    rw [eSp] at es'
    cases es'
    have fb : gA.bo ≤ s1.g.bo := F.bo
    have IB : StI ρ rs s1 := hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh (KsS.of_eq hso1)
    -- the tail, with the need of the head held
    have OT : Own s1.sofp (tel.ents ++ (hed.ents ++ K)) := OS.sub fun lb => by
      simp only [List.map_append, List.count_append]
      omega
    obtain ⟨I2, O2, bo2, K2⟩ := spread_step q (nex := ⟨tel, jmp0 st.g.bo⟩) (K := hed.ents ++ K) Rr okb IB
      (fun x hx => ⟨frS x (List.mem_append_right _ hx), neS x (List.mem_append_right _ hx)⟩) OT
      (fun k hk => by
        rcases List.mem_append.1 hk with hk | hk
        · exact frS k (List.mem_append_left _ hk)
        · have := hK k hk
          omega) e2
    -- the head
    have Rd2 : RelB rs.sofs s2.sofp ρ ld hed := Rd.move (Rens.Le.refl ρ) (fun _ _ => rfl)
      (fun x hx => K2 x (List.mem_append_left _ hx))
    obtain ⟨I3, O3, bo3, K3⟩ := spread_step p (nex := ⟨hed, jmp0 ot⟩) (K := K) Rd2 oka I2
      (fun x hx => ⟨Nat.lt_of_lt_of_le (frS x (List.mem_append_left _ hx)) bo2,
        neS x (List.mem_append_left _ hx)⟩) O2
      (fun k hk => by
        have := hK k hk
        omega) e3
    exact ⟨I3, O3, by omega, fun k hk => by
      rw [K3 k hk, K2 k (List.mem_append_right _ hk)]
      exact KS k hk⟩

set_option maxHeartbeats 1600000 in
/-- **The block of a call whose product is received in parts**: `+simple-next`, `+spread` of the goal's need
along the shape of the callee, the block, `+soft-new` where the call is soft. -/
theorem recvBlock_step {gS : GoalS LS} {gL : CGoalL LS} {ρ : Rens} {rs : Comp.RSt LS} {s0 sR sC : GenSf TM}
    {K : List (LazyEnt LS)} {ret : Rets} {op : Nat → Pole} {o cb out : Nat} {regs : List Nat} {sof : Bool}
    {m : CMS TM Unit}
    (hG : GoalR rs.sofs s0.sofp ρ gS gL) (hgo : LazeOK rs.idg (simpleSM mine gS)) (hI : StI ρ rs s0)
    (hfr : ∀ x ∈ gEnts gL, x.o < s0.g.bo ∧ sureEmpty x.sure = false)
    (hO : Own s0.sofp (gEnts gL ++ K))
    (hK : ∀ k ∈ K, k.o < s0.g.bo) (hth : ∀ lb ∈ gTh gL, ThOK s0 lb)
    (eR : recvBlockS mine ret op gL s0 = some ((o, regs, out), sR))
    (e6 : (if sof = true then (m >>= fun _ => (pure o : CMS TM Nat)) else pure o : CMS TM Nat) sR = some (cb, sC))
    (hm : ∀ s' : GenSf TM, ∃ c, m s' = some ((), { s' with soft := HoonMap.put s'.soft o c })) :
    StI ρ rs sC ∧ Own sC.sofp K ∧ (∀ k ∈ K, k.o < sC.g.bo) ∧ ThOK sC cb ∧ sC.isSoft cb = sof ∧
      s0.g.bo ≤ sC.g.bo ∧ ∀ k ∈ K, HoonMap.get sC.sofp k.o = HoonMap.get s0.sofp k.o := by
  unfold recvBlockS at eR
  obtain ⟨next, s1, e1, eR⟩ := bind_some eR
  obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
  obtain ⟨⟨regs', out'⟩, s2, e2, eR⟩ := bind_some eR
  obtain ⟨⟨r0, rest⟩, s3, e3, eR⟩ := bind_some eR
  obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
  obtain ⟨o', s5, e5, eR⟩ := bind_some eR
  obtain ⟨g5, f5, rfl⟩ := liftS_inv e5
  have eR' : some ((o', regs', out'), ({ ({ s2 with g := g3 } : GenSf TM) with g := g5 } : GenSf TM)) =
      some ((o, regs, out), sR) := eR
  cases eR'
  have hg3 : g3 = s2.g := by
    cases regs with
    | nil => cases f3
    | cons r rs0 =>
      have f3' : some ((r, rs0), s2.g) = some ((r0, rest), g3) := f3
      cases f3'
      rfl
  subst hg3
  obtain ⟨R, b1, en, tb, tn⟩ := simple_stepM hG (labOK_none hI.lab) hth eS
  have IA : StI ρ rs ({ s0 with g := g1 } : GenSf TM) := hI.gen b1
  obtain ⟨I1, O1, bo1, K1⟩ := spread_step ret (nex := next) (st := ({ s0 with g := g1 } : GenSf TM)) (K := K) R hgo IA
    (fun x hx => by
      rw [en] at hx
      have := (hfr x hx).1
      exact ⟨by show x.o < g1.bo; omega, (hfr x hx).2⟩)
    (by rw [en]; exact hO)
    (fun k hk => by
      have := hK k hk
      show k.o < g1.bo
      omega) e2
  have fb : g1.bo ≤ s2.g.bo := bo1
  obtain ⟨ho, b5'⟩ := emit_inv f5
  have b5 : g5.bo = s2.g.bo + 1 := b5'
  obtain ⟨rfl, IC, sp, sg, hsf⟩ := softNew_step (I1.gen (g' := g5) (by omega))
    (by show o < g5.bo; omega) (by rw [ho]; exact I1.top _ (Nat.le_refl _)) e6 hm
  have sg' : sC.g.bo = g5.bo := by rw [sg]
  have sp' : sC.sofp = s2.sofp := sp
  refine ⟨IC, by rw [sp']; exact O1, fun k hk => by have := hK k hk; omega, ⟨by omega, ?_⟩, hsf, by omega,
    fun k hk => by rw [sp']; exact K1 k hk⟩
  rw [sp', ho]
  exact labOK_none I1.lab _ (Nat.le_refl _)

set_option hygiene false in
/-- `+need-ord-alloc-regs` of the callee's need and the block of the call, peeled off the run. -/
local macro "n2_alloc" : tactic => `(tactic|
  (obtain ⟨subNed, s0, e0, hrun1⟩ := bind_some hrun
   obtain ⟨g0, f0, rfl⟩ := liftS_inv e0
   obtain ⟨hord, b0⟩ := allocRegs_ord ned f0
   obtain ⟨cb, sC, eCB, hrunT⟩ := bind_some hrun1
   have I0 : StI ρ rs ({ st with g := g0 } : GenSf TM) := hI.gen (by omega)))

set_option hygiene false in
/-- The block of a call that returns, then the tail. -/
local macro "n2_call" : tactic => `(tactic|
  (obtain ⟨next, s1, e1, eCB1⟩ := bind_some eCB
   obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
   obtain ⟨⟨out, pro⟩, s2, e2, eCB2⟩ := bind_some eCB1
   obtain ⟨o, s5, e5, e6⟩ := bind_some eCB2
   obtain ⟨g5, f5, rfl⟩ := liftS_inv e5
   obtain ⟨IC, OC, KC, thC, hsf, boC, KfC⟩ := callBlock_step (s0 := ({ st with g := g0 } : GenSf TM)) hG' I0 hO
     (fun k hk => by have := hK k hk; show k.o < g0.bo; omega) (hth0 g0 (by omega)) eS e2 f5 e6
     (fun s' => ⟨_, rfl⟩)
   have boC' : g0.bo ≤ sC.g.bo := boC
   exact tail IC OC KC thC (hsf.trans hsofR) (by omega) KfC hord hdr hrunT))

set_option hygiene false in
/-- `+need-ord-alloc-regs`, then `+callee-rets` of a call with no key, and the block of the call, peeled off. -/
local macro "n2_allocR" : tactic => `(tactic|
  (obtain ⟨subNed, s0, e0, hrun1⟩ := bind_some hrun
   obtain ⟨g0, f0, rfl⟩ := liftS_inv e0
   obtain ⟨hord, b0⟩ := allocRegs_ord ned f0
   obtain ⟨ret, sR, eRt, hrun1⟩ := bind_some hrun1
   have hsR := liftO_same eRt
   subst hsR
   obtain ⟨cb, sC, eCB, hrunT⟩ := bind_some hrun1
   have I0 : StI ρ rs ({ st with g := g0 } : GenSf TM) := hI.gen (by omega)))

set_option hygiene false in
/-- The block of a call that receives its product in the parts of the callee's shape, then the tail. -/
local macro "n2_recv" : tactic => `(tactic|
  (obtain ⟨⟨o, regs, out⟩, sRB, eRB, e6⟩ := bind_some eCB
   obtain ⟨IC, OC, KC, thC, hsf, boC, KfC⟩ := recvBlock_step (s0 := ({ st with g := g0 } : GenSf TM)) hG' hgoE I0
     (fun x hx => ⟨by have := (hfr x hx).1; show x.o < g0.bo; omega, (hfr x hx).2⟩) hO
     (fun k hk => by have := hK k hk; show k.o < g0.bo; omega) (hth0 g0 (by omega)) eRB e6
     (fun s' => ⟨_, rfl⟩)
   have boC' : g0.bo ≤ sC.g.bo := boC
   exact tail IC OC KC thC (hsf.trans hsofR) (by omega) KfC hord hdr hrunT))

set_option hygiene false in
/-- The branch where the product of the call is dropped. -/
local macro "n2_drop" kD:term : tactic => `(tactic|
  (have hdrT : (pu && dropG (GoalS.next l)) = true := by
     show (pu && noneEq l) = true
     rw [hdropEq l laz th0 rfl rfl, ← hpuR]
     exact h
   obtain ⟨nexFol, s2, e2, hrun2⟩ := bind_some hrun
   obtain ⟨nexFol', s3, e3, hrun3⟩ := bind_some hrun2
   obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
   obtain ⟨lf0, rs1, lf, rs2, ρ2, eQ, eP, le2, R3, I3, ok3, fr3, O3, bo3, id3, K3, sf3, th3⟩ :=
     walk_qpast hQ hcp hhp hI hO.right hK (hth _ (List.mem_singleton.2 rfl)) e2 eP3
   obtain ⟨l', rs', ρ', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
     walk_last (rs := rs2) (s := ({ s2 with g := g3 } : GenSf TM)) (K := K) hP
       (gS1 := GoalS.next noneL) (gL1 := CGoalL.next (Lazy.ofSure Sure.bunt) nexFol'.th)
       (GoalR.next _ (relB_bunt BlkE.nil)) (lazeOK_none _)
       (fun e he => absurd he List.not_mem_nil) R3 ok3 I3 fr3 O3
       (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
       (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th3) hrun3
   have boL' : g3.bo ≤ st'.g.bo := boL
   have eSh := shape_callDrop (k := $kD) (ka := ka) hpuS hdrT eQ eP eL
   exact ⟨l', rs', ρ', eSh, le2.trans leL, RL, IL, lazeOK_final hs hgo eSh, frL, OL, by omega, by omega,
     fun k hk => (KL k hk).trans (K3 k hk), fun i hi => (sfL i (by omega)).trans (sf3 i hi), thL⟩))

set_option maxHeartbeats 6400000 in
/-- **The case `%2` at a direct call.**  What it takes of the two environments: the tables of code are one
(`hc`), the flag `pure` of `+run` is the flag of `+run-shape` (`hpuE`), the needs are one (`hndE`) and are pieces
(`hpcE`), and the test of the soft branch of `+run-shape`, where it returns, is `sof` of `+run` (`hsofE`). -/
theorem walk_n2_dir {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell}
    {k : Option Noun} {ka : SiteK} (hc : env.cod = senv.pure) (hmi : env.mine = senv.mine)
    (hpuE : ∀ b pu, senv.pure b = some pu → env.pure b = pu)
    (hndE : ∀ b, env.need b = senv.need b)
    (hpcE : ∀ b n, senv.need b = some n → NormO n → Pc n)
    (hsofE : ∀ (p q : Nomm) (b : Bell) (k : Option Noun) (a : Sock) (ned : NeedOrd) (r : Bool),
      softTest senv p q b k a ned (if senv.jet b then NeedOrd.none else senv.sure b) = some r →
      env.sof a p q b ned = r)
    (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n2 p q (some (b, k, ka))) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp hs.2.1
  have hQ := hq hs.2.2
  have hcp : hinted env.cod p = hinted senv.pure p := by rw [hc]
  have hhp := Total.ShOK.hinted hs.2.1
  have hhq := Total.ShOK.hinted hs.2.2
  have hgoE : LazeOK rs.idg (simpleSM env.mine gS) := by rw [hmi]; exact hgo
  obtain ⟨⟨pu, hpuS⟩, ⟨nB, hnB, hnorm⟩, hless⟩ := hs.1 b k ka rfl
  have hpuR : env.pure b = pu := hpuE b pu hpuS
  -- the test of `drop` is one
  have hdropEq : ∀ (l : Laze LS) (z : Lazy LS) (th : Jmp), gS = GoalS.next l → gL = CGoalL.next z th →
      noneEq l = noneEquivalentL z := by
    intro l z th e1 e2
    subst e1; subst e2
    cases hG with
    | next _ R => exact noneEq_rel R (fun e he => (hgo.ent e he).2.1) (fun x hx => (hfr x hx).2)
  -- the need of the call, as both sides take it
  obtain ⟨ned, hned, hnedR, hpcN⟩ : ∃ ned, memoNeed k (senv.need b) = some ned ∧
      memoNeed k (env.need b) = some ned ∧ Pc ned := by
    rw [hndE]
    rcases k with _ | (a | ⟨x, y⟩)
    · exact ⟨nB, hnB, hnB, hpcE b nB hnB hnorm⟩
    · exact ⟨nB, hnB, hnB, hpcE b nB hnB hnorm⟩
    · exact ⟨NeedOrd.this, rfl, rfl, trivial⟩
  obtain ⟨sofS, hst, hsne⟩ := softTest_some (env := senv) (p := p) (q := q) (b := b) (k := k) (a := ka)
    (ned := ned) (sur := if senv.jet b then NeedOrd.none else senv.sure b) hless.1 hhp hhq
  have hsofR : env.sof ka p q b ned = sofS := hsofE p q b k ka ned sofS hst
  -- a call that is made, from its block on
  have tail : ∀ {cb : Nat} {subNed : Need} {sC : GenSf TM},
      StI ρ rs sC → Own sC.sofp K → (∀ k ∈ K, k.o < sC.g.bo) → ThOK sC cb → sC.isSoft cb = sofS →
      st.g.bo ≤ sC.g.bo → (∀ k ∈ K, HoonMap.get sC.sofp k.o = HoonMap.get st.sofp k.o) →
      needToOrd subNed = ned → (pu && dropG gS) = false →
      (do
        let nexArg ← withSoft fun sf =>
          if sf cb then softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
          else pure ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else runLCS2 env snd q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region :
            CMS TM (NextL LS))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← runLCS2 env snd p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz : CMS TM (NextL LS)) sC = some (nex, st') →
      ∃ l rs' ρ', runShape senv (Nomm.n2 p q (some (b, k, ka))) gS rs = some (l, rs') ∧ ρ.Le ρ' ∧
        RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧ LazeOK rs'.idg l ∧
        (∀ x ∈ nex.laz.ents, x.o < st'.g.bo ∧ sureEmpty x.sure = false) ∧
        Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
        (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
        (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
    intro cb subNed sC IC OC KC thC hsf boC KfC hsub hdr hrunT
    subst hsub
    obtain ⟨lf0, rs1, lf, rs2, l, rs', ρ', eQ, eP, eL, hne, le, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
      walk_callTail hP hQ hcp hhp IC OC KC thC hsf hpcN hrunT
    have eSh := shape_call hpuS hdr eQ eP hned hst hne eL
    exact ⟨l, rs', ρ', eSh, le, RL, IL, lazeOK_final hs hgo eSh, frL, OL, Nat.le_trans boC boL, idL,
      fun k hk => (KL k hk).trans (KfC k hk), sfL, thL⟩
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  unfold callLS at hrun
  dsimp only at hrun
  have hth0 : ∀ g0 : Comp.Gen TM, st.g.bo ≤ g0.bo → ∀ lb ∈ gTh gL, ThOK ({ st with g := g0 } : GenSf TM) lb :=
    fun g0 hb lb h => ⟨by have := (hth lb h).1; show lb < g0.bo; omega, (hth lb h).2⟩
  rcases k with _ | kk
  · have hnR : env.need b = some ned := hnedR
    rw [hnR] at hrun
    dsimp only at hrun
    cases hG with
    | pick z o' =>
      have hG' := GoalR.pick (sofs := rs.sofs) (sofp := st.sofp) (ρ := ρ) z o'
      have hdr : (pu && dropG (GoalS.pick : GoalS LS)) = false := by simp [dropG]
      n2_allocR
      dsimp only at eCB
      n2_recv
    | done =>
      have hG' := GoalR.done (sofs := rs.sofs) (sofp := st.sofp) (ρ := ρ)
      have hdr : (pu && dropG (GoalS.done : GoalS LS)) = false := by simp [dropG]
      n2_allocR
      cases hdc : decide (ret = env.mine) with
      | true =>
        -- the callee returns in the shape of this function: a tail call
        rw [hdc] at eCB
        dsimp only at eCB
        obtain ⟨o, s5, e5, e6⟩ := bind_some eCB
        obtain ⟨g5, f5, rfl⟩ := liftS_inv e5
        obtain ⟨ho, b5'⟩ := emit_inv f5
        have b5 : g5.bo = g0.bo + 1 := b5'
        obtain ⟨rfl, IC, sp, sg, hsf⟩ := softNew_step (I0.gen (g' := g5) (by omega))
          (by show o < g5.bo; omega) (by rw [ho]; exact I0.top _ (Nat.le_refl _)) e6 (fun s' => ⟨_, rfl⟩)
        have sg' : sC.g.bo = g5.bo := by rw [sg]
        have sp' : sC.sofp = st.sofp := sp
        exact tail IC (by rw [sp']; exact hO) (fun k hk => by have := hK k hk; omega)
          ⟨by omega, by rw [sp', ho]; exact labOK_none hI.lab _ (by show st.g.bo ≤ g0.bo; omega)⟩
          (hsf.trans hsofR) (by omega) (fun k hk => by rw [sp']) hord hdr hrunT
      | false =>
        -- another shape: the product is received in the parts of the callee's shape
        rw [hdc] at eCB
        dsimp only at eCB
        n2_recv
    | @next l laz th0 R =>
      have hG' := GoalR.next (sofs := rs.sofs) (sofp := st.sofp) (ρ := ρ) th0 R
      dsimp only at hrun
      by_cases h : (env.pure b && noneEquivalentL laz) = true
      · rw [ite_eq_left h] at hrun
        dsimp only at hrun
        n2_drop (Option.none)
      · rw [ite_eq_right h] at hrun
        dsimp only at hrun
        have hdr : (pu && dropG (GoalS.next l)) = false := by
          show (pu && noneEq l) = false
          rw [hdropEq l laz th0 rfl rfl, ← hpuR]
          simpa using h
        n2_allocR
        n2_recv
  · obtain ⟨nd, hnd⟩ : ∃ nd, env.need b = nd := ⟨_, rfl⟩
    rw [hnd] at hrun hnedR
    rcases nd with _ | nd0
    all_goals (dsimp only at hrun; rw [hnedR] at hrun; dsimp only at hrun)
    all_goals (
      cases hG with
      | pick z o' =>
        have hG' := GoalR.pick (sofs := rs.sofs) (sofp := st.sofp) (ρ := ρ) z o'
        have hdr : (pu && dropG (GoalS.pick : GoalS LS)) = false := by simp [dropG]
        n2_alloc
        unfold keyBlockS at eCB
        n2_call
      | done =>
        have hG' := GoalR.done (sofs := rs.sofs) (sofp := st.sofp) (ρ := ρ)
        have hdr : (pu && dropG (GoalS.done : GoalS LS)) = false := by simp [dropG]
        n2_alloc
        unfold keyBlockS at eCB
        n2_call
      | @next l laz th0 R =>
        have hG' := GoalR.next (sofs := rs.sofs) (sofp := st.sofp) (ρ := ρ) th0 R
        dsimp only at hrun
        by_cases h : (env.pure b && noneEquivalentL laz) = true
        · rw [ite_eq_left h] at hrun
          dsimp only at hrun
          n2_drop (some kk)
        · rw [ite_eq_right h] at hrun
          dsimp only at hrun
          have hdr : (pu && dropG (GoalS.next l)) = false := by
            show (pu && noneEq l) = false
            rw [hdropEq l laz th0 rfl rfl, ← hpuR]
            simpa using h
          n2_alloc
          unfold keyBlockS at eCB
          n2_call)

end Drv
end Formalization.SkaModel.RunSpec
