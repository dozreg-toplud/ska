import lemmas.Fin.FinShapeSix

/-!
# The walk at the birth of a soft entry (track FIN, run thirteen)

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

The piece of a birth is the callee's need, which must be a PIECE (`Pc`: normal and with no `%lax`); that is a
static premise on the table of needs here (`NormO` of the totality track's `BellOK` does not exclude `%lax`).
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
  · rw [if_pos hse] at hE
    cases hE
  · rw [if_neg hse] at hE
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
    rw [if_neg (by rw [hse]; exact Bool.false_ne_true)]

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
  · rw [if_neg h] at hp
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
    {rqS : GoalS LS → SM LS (Laze LS)} {rq : CGoalL LS → List Nat → CMS TM (NextL LS)} (hQ : WalkF rqS rq)
    (hcp : hinted env.cod p = hinted senv.pure p) (hp' : ∃ b, hinted senv.pure p = some b)
    {th : Jmp} {region : List Nat} {rs : Comp.RSt LS} {sB s2 : GenSf TM} {ρ : Rens} {K' : List (LazyEnt LS)}
    {sff : Bool} {nexFol nexFol' : NextL LS} {g3 : Gen TM}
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
      rw [if_pos rfl] at e2
      have e2' : some ((⟨Lazy.ofSure Sure.bunt, th⟩ : NextL LS), sB) = some (nexFol, s2) := e2
      cases e2'
      exact ⟨noneL, rs, ρ, by rw [if_pos rfl]; rfl, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI, lazeOK_none _,
        fun x hx => absurd hx List.not_mem_nil, hO, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl,
        fun _ _ => rfl, hth⟩
    | false =>
      rw [if_neg Bool.false_ne_true] at e2
      obtain ⟨l2, rs1, ρ1, eS2, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩ :=
        hQ (GoalS.next noneL) (CGoalL.next (Lazy.ofSure Sure.bunt) th) region rs sB s2 ρ nexFol K'
          (GoalR.next _ (relB_bunt BlkE.nil)) (lazeOK_none _) hI (fun e he => absurd he List.not_mem_nil) hO hK
          (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact hth) e2
      exact ⟨l2, rs1, ρ1, by rw [if_neg Bool.false_ne_true]; exact eS2, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1,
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
    (hP : WalkF rpS rp) (hQ : WalkF rqS rq)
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
    rw [if_neg Bool.false_ne_true] at e1'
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
    rw [if_neg Bool.false_ne_true]
    exact eL
  | true =>
    rw [if_pos rfl] at e1'
    obtain ⟨c, l0, o, h, n, rfl, ho, hh, hn, hc, bD, spD, soD, rfl, hse⟩ := softBond_inv e1'
    have hne := ord_ne_of_sure hse
    have bD' : sD.g.bo = sC.g.bo + 4 := bD
    have ID : StI ρ rs sD := by
      refine hI.withTop (fun lb q hq => ?_) (by omega) (fun x hx => ?_)
      · rw [spD, HoonMap.get_put] at hq
        show lb < sD.g.bo
        by_cases e : lb = n
        · omega
        · rw [if_neg e] at hq
          have := hI.lab lb q hq
          omega
      · have hx' : sD.g.bo ≤ x := hx
        rw [soD, HoonMap.get_put, if_neg (by omega), HoonMap.get_del]
        have hcb' : cb < sC.g.bo := hcb.1
        rw [if_neg (by show ¬ x = cb; omega)]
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
      rw [spD, HoonMap.get_put, if_neg (by omega)]
      exact labOK_none hI.lab _ (by omega)⟩
    have KD : ∀ k ∈ K, HoonMap.get sD.sofp k.o = HoonMap.get sC.sofp k.o := fun k hk => by
      have := hK k hk
      rw [spD, HoonMap.get_put, if_neg (by omega)]
    have hsnD : HoonMap.get sD.sofp n = some ⟨o, 1, 1⟩ := by
      rw [spD, HoonMap.get_put, if_pos rfl]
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
    rw [if_pos rfl]
    exact eL

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms softBond_inv
open Formalization.SkaModel.RunSpec.Drv in
#print axioms birth_rel
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_callTail
