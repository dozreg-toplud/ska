import lemmas.Compiler.PokeLinkOpt
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.NoLtiStraight
import lemmas.Ska.TotInvSoftReq
import lemmas.Ska.CoerceOKOf
import lemmas.Ska.TotInvDefStraight
import lemmas.Ska.TotInvFinDone
import lemmas.Ska.RawInvSoftEmit
import lemmas.Ska.RawInvCLKUKey
import lemmas.Compiler.CompSccLoopSoftFinGate

/-!
# `TotInv` of the n-ary soft straight at the finish (tracks O19, O30)

`Compiler.optTotal_of_inv` asks `StInv`, `Opt.TotInv` and `ReadsLoop` of the raw straight.  At the
n-ary soft finish on treaps (`finishLFCS2 .. TreapMap.tap ..`), `StInv` is a theorem
(`stInv_finishLFCS2_treap`, track O18), and so are three of the seven clauses of `TotInv`
(`totInv_iff`): `Acyclic` (`StInv.acyclic`), `NoLti` (`finishLFCS2_noLti`, track O3) and, since
track O30, `ParNodup` (`Raw.parNodup_finishLFCS2`, below) from three facts of the run:

* `CoerceOK`: a theorem since track C1 (`Raw.coerceOK_holds`, `CoerceOKOf.lean`: `+coerce-lazy` makes
  no block parameter, grows `re`, keeps the req fact),
* `SoftReqEnd` (after the run every need of a soft entry's `req` has distinct registers below `re`;
  `+soft-try`'s merge has them as parameters): a theorem since track O32 (`Raw.softReqEnd_of`,
  `TotInvSoftReq.lean`),
* `KeyFree` at the state handed to `finPes` (a premise: no parameter a key of `cond`: `+to-straight`
  renames through `unproxy`; executed at the 483, `checks/Ska/TotInvGenCheck.lean`, track O19).

`PassOK` follows from `DownPar` (`downPar_passOK`).  The other clauses are premises:

* `DefFirst`: HOLDS at every registered compile since track L1's `+soft-emit` (the head's body first:
  failures 6 -> 0 soft, 1 -> 0 mean, `checks/Ska/TotInvGenCheck.lean`); open as a theorem;
* `DownPar`: holds on every state of the run and on the straight at the 483 registered compiles
  (`TotInvGenCheck`, `RawStRunCheck` modes `256` / `512`); open as a theorem (README Gaps).

`DefOnceR` is a theorem at every `pes` (tracks O41, O46, O47, K1, K1b: `defOnceR_finishLFCS2_treap`;
at a pessimized need `+coerce-soft` is counted, `kd_coerceSoftM`, and `defOnceR_finPes`).

* **`Raw.ab_finState`**, **`Raw.parNodup_finishLFCS2`** (moved here from `TotInvSoftDone.lean` by
  track O39, so they can use `coerceOK_holds` and `softReqEnd_of`: `CoerceOKOf` imports
  `TotInvSoftDone`): `AB` at the `FinState` and `ParNodup` of the straight;
* **`totInv_finishLFCS2_treap`**: `TotInv` of the straight from those;
* **`optTotal_finishLFCS2_treap`**: `OptTotal` of the straight from those and `ReadsLoop`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`AB` and the req fact where `+soft-done` starts** (track W28i, the first half of `ab_finState`):
through the run (`ab_runLCS2`), `+need-ord-alloc-regs`, `+coerce-lazy` (`coerceOK_holds`); the req
fact from `softReqEnd_of` and `CoerceOK.req` on the tree that `gx_runLCS2` gives. -/
theorem abReq_softStart {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need} {g2 : Comp.Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2))
    (h3 : coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3)) :
    AB g3.g ∧ SoftReqLt g3.g g3.soft := by
  have hC : CoerceOK S Map := coerceOK_holds
  have hR : SoftReqEnd (S := S) (Map := Map) env snd nm := softReqEnd_of env snd nm
  have A0 : AB (GenSf.ofGen (gen0 : Comp.Gen Map)).g := fun k b hb => by
    simp only [GenSf.ofGen, gen0, HoonMap.get_empty] at hb; cases hb
  have A1 := ab_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial A0 h1
  have G1 := (gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  have A2 : AB g2 := ((abT_of (P := fun _ => True) (nrk_needOrdAllocRegs ord) fun _ _ _ _ _ => trivial).run g1.g _ g2 A1 trivial h2).1
  have r2 := ((nrk_needOrdAllocRegs ord).up.up g1.g _ g2 h2).re
  have A3 : AB g3.g := ab_of_le ((hC.np nedFinal less nex.th.there nex.laz (PBR g2.re) (pbr_nil _)).run ⟨g2, g1.soft⟩ _ _ A2 trivial h3).1
    (hC.re _ _ _ _ _ _ _ h3)
  have G2 : GXL g2.re nex.laz := ⟨G1.1, fun y hy => Nat.lt_of_lt_of_le (G1.2 y hy) r2⟩
  have R1 : SoftReqLt g2 g1.soft := fun k e he p hp => ndLt_mono (hR nex g1 h1 k e he p hp) r2
  exact ⟨A3, hC.req _ _ _ _ _ _ _ h3 G2 R1⟩

/-- **`AB` at the state handed to `finPes`**: where `+soft-done` starts (`abReq_softStart`), then
`+soft-done` (`ab_softDone`), the baked immediates. -/
theorem ab_finState {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {g4 : Comp.Gen Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hF : FinState (S := S) env snd tapS nm ord less bake g4) : AB g4 := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩ := hF
  obtain ⟨A3, R3⟩ := abReq_softStart h1 h2 h3
  have A3' := ab_softDone (R := g3.g.re) h4 A3 (Nat.le_refl _) fun p hp => R3 p.1 p.2 (hT _ p hp)
  exact ((abT_of (P := fun _ => True) (nrk_addOps _ _) fun _ _ _ _ _ => trivial).run g3' _ g4 A3' trivial h5).1

/-- **`ParNodup` of the n-ary soft straight** from the proxy fact at the state handed to `finPes`
(`KeyFree`, executed at the 483); `CoerceOK` and the req fact at the end of the run are theorems. -/
theorem parNodup_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2)
    (hK : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → KeyFree g4)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : Opt.ParNodup c.blocks := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', g4, hs, hp⟩ := finState_of h
  have hF : FinState (S := S) env snd tapS nm ord less bake g4 := ⟨nex, g1, nedFinal, g2, g3, g3', hs⟩
  exact parNodup_finPes (ab_finState hT hF) (hK g4 hF) hp

#check @abReq_softStart
#check @ab_finState
#check @parNodup_finishLFCS2
#print axioms parNodup_finishLFCS2

/-! ## `DefOnceR` of the straight at no pessimization (track O41) -/

/-- The proxy fact on the definitions gives `KeyFree` (parameters only). -/
theorem keyFree_of_keyDefFree {g : Comp.Gen Map} (h : KeyDefFree g.cond g.blocks) : KeyFree g :=
  keyDefFree_par h

/-! ## `KeyDefFree` at the `FinState` (track K1) -/

/-- **The keys of `cond` below `re`**, each once. -/
def keyList (g : Comp.Gen Map) : List Nat := (List.range g.re).filter fun y => (HoonMap.get g.cond y).isSome

theorem keyList_count_le (g : Comp.Gen Map) (y : Nat) : (keyList g).count y ≤ 1 :=
  count_le_one_of_nodup ((List.nodup_range).filter _) y

theorem mem_keyList {g : Comp.Gen Map} {y : Nat} : y ∈ keyList g ↔ y < g.re ∧ (HoonMap.get g.cond y).isSome = true := by
  simp [keyList, List.mem_filter, List.mem_range]

/-- **The potential over `keyDK` is the one over `defD` with the keys listed** (from `keyDK`). -/
theorem gxd_defD_keyList [MapKeys Map] {g : Comp.Gen Map} {l : List Nat} (h : GXD (keyDK fun _ => false) g l) :
    GXD defD g (l ++ keyList g) := fun y => by
  have h1 := h y
  have h2 := keyList_count_le g y
  have h3 : (keyList g).count y ≤ keyI (fun _ => false) g y := by
    by_cases hm : y ∈ keyList g
    · have := (mem_keyList.mp hm).2
      have : keyI (fun _ => false) g y = 1 := by unfold keyI; simp [this]
      omega
    · rw [List.count_eq_zero.mpr hm]; exact Nat.zero_le _
  simp only [keyDK, List.count_append] at h1 ⊢
  omega

/-- **Back to `keyDK`** at a later state with the same `cond` and a larger `re`. -/
theorem gxd_keyDK_of_keyList [MapKeys Map] {g g' : Comp.Gen Map} {l : List Nat} (hc : g'.cond = g.cond)
    (hk : ∀ y, (HoonMap.get g.cond y).isSome = true → y < g.re) (h : GXD defD g' (l ++ keyList g)) :
    GXD (keyDK fun _ => false) g' l := fun y => by
  have h1 := h y
  have h3 : keyI (fun _ => false) g' y ≤ (keyList g).count y := by
    unfold keyI
    rw [hc]
    split
    · rename_i hy
      simp only [Bool.false_or] at hy
      exact List.count_pos_iff.mpr (mem_keyList.mpr ⟨hk y hy, hy⟩)
    · exact Nat.zero_le _
  simp only [keyDK, List.count_append] at h1 ⊢
  omega

/-- **The potential over `keyDK` at the state handed to `finPes`, of the residual need's registers**
(track K1; track K1b: of `(bake nedFinal).1`, the need `finPes` reads, before: of none): `GXD keyDK`
through the run, `+need-ord-alloc-regs` and `+coerce-lazy` (`du_coerced` at the family `keyDK`),
`+soft-done` (it keeps `cond`, `kc_softEmit`; its count at `defD` with the keys of `cond` listed,
`SoftDoneCnt`), the baked immediates (`DAx.bakedImm` at `keyDK`, to the residual need). -/
theorem gxd_finStages [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need}
    {g2 : Comp.Gen Map} {g3 : GenSf Map} {g3' g4 : Comp.Gen Map}
    (hS : SoftDoneCnt (S := S) env snd tapS nm ord less) (hB : BakeRegs bake)
    (hs : FinStages env snd tapS nm ord less bake nex g1 nedFinal g2 g3 g3' g4) :
    GXD (keyDK fun _ => false) g4 (flattenNeed (bake nedFinal).1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have G3 : GXD (keyDK fun _ => false) g3.g (reqPot g3.soft ++ flattenNeed nedFinal) :=
    du_coerced dFam_keyDK dAx_keyDK kuSteps_keyDK gxd_keyDK_gen0 env snd nm ord less h1 h2 h3
  have hk : ∀ y, (HoonMap.get g3.g.cond y).isSome = true → y < g3.g.re := fun y hy => by
    have := G3 y
    have : keyI (fun _ => false) g3.g y = 1 := by unfold keyI; simp [hy]
    simp only [keyDK] at *
    split at *  <;> omega
  have G3' := hS nex g1 nedFinal g2 g3 g3' h1 h2 h3 h4 _ (by
    have := gxd_defD_keyList G3; rwa [List.append_assoc] at this)
  have G3k := gxd_keyDK_of_keyList (Comp.kc_softDone softEmit (fun o s => kc_softEmit o s) tapS g3 g3' h4) hk G3'
  simpa using gxd_of_kurT ((dAx_keyDK (Map := Map) fun _ => false).bakedImm hB nedFinal nex.th.there)
    (X := fun _ => []) trivial h5 (by simpa using G3k)

/-- **`KeyDefFree` at the `FinState`** (track K1): from `gxd_finStages`. -/
theorem keyDefFree_finState [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {g4 : Comp.Gen Map}
    (hS : SoftDoneCnt (S := S) env snd tapS nm ord less) (hB : BakeRegs bake)
    (hF : FinState (S := S) env snd tapS nm ord less bake g4) : KeyDefFree g4.cond g4.blocks := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', hs⟩ := hF
  exact (keyDefFree_of_gxd (gxd_finStages hS hB hs)).1

/-- **`DefOnceR` of the straight `finPes` returns at no pessimization**: `+to-straight` keeps
`DefUniq` (`toStraightF_defUniq`) given the renaming fact, which the proxy fact on the definitions
gives (`unproxyInj_of`). -/
theorem defOnceR_finPes_none {ring : Bell → Option Noun} {ned : Need} {o : Nat} {g : Comp.Gen Map}
    {c : Straight Map} (hU : DefUniq g.blocks) (hK : KeyDefFree g.cond g.blocks)
    (h : finPes ring Option.none ned o g = some c) : Opt.DefOnceR c.blocks :=
  defOnceR_of_defUniq (toStraightF_defUniq hU (unproxyInj_of hK) h)

/-! ## `+coerce-soft` at a measure (track K1b) -/

section CoerceSoft
variable {D : Comp.Gen Map → Nat → Nat}

theorem flattenNeed_both (r : Nat) (a b : Need) : flattenNeed (Need.both r a b) = [r] ++ (flattenNeed a ++ flattenNeed b) :=
  rfl

/-- **The walk of `+coerce-soft` at a measure**: from the registers of the need and of `req` to those
of the need it returns and of its `req`; it only takes fresh registers (`+re`). -/
theorem kd_coerceSoftW [MapKeys Map] (Dx : DAx (Map := Map) D) : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)),
    KD D (flattenNeed ned ++ reqFlat req) (coerceSoftW np ned req : CM Map (Need × List (Nat × Need)))
      (fun x => flattenNeed x.1 ++ reqFlat x.2)
  | NeedOrd.none, ned, req => by
    unfold coerceSoftW
    exact kur_ite _ (kur_pure (fun _ _ => trivial) fun y => by
      simp only [flattenNeed, List.count_append, List.count_nil]; omega) kur_fail
  | NeedOrd.this, ned, req => by
    unfold coerceSoftW
    cases ned with
    | this r => exact kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _
    | none =>
      exact kur_bind (Dx.re' _) fun r => kur_pure (fun _ _ => trivial) fun y => by
        simp only [flattenNeed, List.count_append, List.count_nil]; omega
    | pair h t =>
      exact kur_bind (Dx.re' _) fun r => kur_pure (fun _ _ => trivial) fun y => by
        simp only [flattenNeed, reqFlat, List.flatMap_cons, List.count_append]; omega
    | both r0 h t =>
      exact kur_bind (Dx.re' _) fun r => kur_pure (fun _ _ => trivial) fun y => by
        simp only [flattenNeed_both, flattenNeed, reqFlat, List.flatMap_cons, List.count_append]; omega
  | NeedOrd.pair p q, ned, req => by
    have go : ∀ h t, (∀ y, (flattenNeed h ++ flattenNeed t ++ reqFlat req).count y ≤
          (flattenNeed ned ++ reqFlat req).count y) →
        KD D (flattenNeed ned ++ reqFlat req) ((do
          let (hed, req1) ← coerceSoftW p h req
          let (tel, req2) ← coerceSoftW q t req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2)) :
            CM Map (Need × List (Nat × Need))) (fun x => flattenNeed x.1 ++ reqFlat x.2) := fun h t hc => by
      refine kur_bind (kd_frame (kd_coerceSoftW Dx p h req) (flattenNeed t) fun y => by
        have := hc y; simp only [List.count_append] at this ⊢; omega) fun ⟨hed, req1⟩ => ?_
      refine kur_bind (kd_frame (kd_coerceSoftW Dx q t req1) (flattenNeed hed) fun y => by
        simp only [List.count_append]; omega) fun ⟨tel, req2⟩ => ?_
      exact kur_ite _ kur_fail (kur_pure (fun _ _ => trivial) fun y => by
        simp only [flattenNeed, List.count_append]; omega)
    unfold coerceSoftW
    cases ned <;> first
      | exact go _ _ fun y => by simp only [flattenNeed, List.count_append, List.count_nil]; omega
      | exact kur_fail
  | NeedOrd.both p q, ned, req => by
    have go : ∀ (ri : List Nat) r h t, (∀ y, ([r] ++ (flattenNeed h ++ flattenNeed t) ++ reqFlat req).count y ≤
          ri.count y) →
        KD D ri ((do
          let (hed, req1) ← coerceSoftW p h req
          let (tel, req2) ← coerceSoftW q t req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, req2)) :
            CM Map (Need × List (Nat × Need))) (fun x => flattenNeed x.1 ++ reqFlat x.2) := fun ri r h t hc => by
      refine kur_bind (kd_frame (kd_coerceSoftW Dx p h req) ([r] ++ flattenNeed t) fun y => by
        have := hc y; simp only [List.count_append] at this ⊢; omega) fun ⟨hed, req1⟩ => ?_
      refine kur_bind (kd_frame (kd_coerceSoftW Dx q t req1) ([r] ++ flattenNeed hed) fun y => by
        simp only [List.count_append]; omega) fun ⟨tel, req2⟩ => ?_
      exact kur_ite _ kur_fail (kur_pure (fun _ _ => trivial) fun y => by
        simp only [flattenNeed_both, List.count_append]; omega)
    unfold coerceSoftW
    cases ned with
    | none =>
      exact kur_bind (Dx.re' _) fun r => go _ r _ _ fun y => by
        simp only [flattenNeed, List.count_append, List.count_nil]; omega
    | this r =>
      exact go _ r _ _ fun y => by
        simp only [flattenNeed, List.count_append, List.count_nil]; omega
    | pair h t =>
      exact kur_bind (Dx.re' _) fun r => go _ r _ _ fun y => by
        simp only [flattenNeed, List.count_append]; omega
    | both r h t =>
      exact go _ r _ _ fun y => by
        simp only [flattenNeed_both, List.count_append]; omega

/-- **`+coerce-soft` at a measure** (O41 3.3): from the registers of the need to those of the need it
returns.  The walk keeps a register of the need or moves it into `req`; the fail block defines
`+soft-cons`'s fresh registers; each `+mono-try-call` of `req` defines its need's registers
(`kd_monoTryLoop`: the `mov`, the fresh `hed`/`tal`). -/
theorem kd_coerceSoftM [MapKeys Map] (Dx : DAx (Map := Map) D) (b : Bell) (rin : Option Noun) (np : NeedOrd)
    (ned : Need) (o : Nat) :
    KD D (flattenNeed ned) (coerceSoftM b rin np ned o : CM Map (Need × Nat)) (fun x => flattenNeed x.1) := by
  unfold coerceSoftM
  refine kur_bind (kd_out (kd_coerceSoftW Dx np ned []) (fun y => by simp [reqFlat])
    fun _ _ => Nat.le_refl _) fun ⟨nd, req⟩ => ?_
  refine kur_bind (kd_frame (Dx.rb UpM.get' (fun g x g' e => by cases e; rfl) KC.get') (flattenNeed nd ++ reqFlat req)
    fun y => by simp) fun g => ?_
  refine kur_ite _ (kur_pure (fun _ _ => trivial) fun y => by simp only [List.count_append]; omega) ?_
  refine kur_bind (kd_frame (kd_softConsM Dx [] nd 1 b.less) (flattenNeed nd ++ reqFlat req) fun y => by
    simp) fun ⟨kon, rub⟩ => ?_
  refine kur_bind (Dx.emit _ _ (flattenNeed nd ++ reqFlat req) fun y => by
    rw [show blockDefs ⟨[], kon, jumpOpR b rin (some rub) []⟩ = defsOf kon from rfl]
    simp only [List.count_append]; omega) fun fail => ?_
  refine kur_bind (kd_frame (kd_tryFold (fun p : Nat × Need => p.2) _ (fun nxt p => by
      obtain ⟨r, n⟩ := p; exact kd_monoTryLoop Dx _ _ _ _) req o) (flattenNeed nd) fun y => by
    simp only [reqFlat, List.count_append]; omega) fun first => ?_
  exact kur_pure (fun _ _ => trivial) fun y => by simp

end CoerceSoft

/-- **`DefOnceR` of the straight `finPes` returns, at every `pes`** (track K1b), from the potential over
`keyDK` of the need it reads: at a pessimized need `+coerce-soft` counts it to the need it returns
(`kd_coerceSoftM` at `keyDK`), so `DefUniq` and `KeyDefFree` hold after it, and `+to-straight` keeps
`DefUniq` (`defOnceR_finPes_none` at the state `+coerce-soft` returns). -/
theorem defOnceR_finPes [MapKeys Map] {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)} {ned : Need}
    {o : Nat} {g : Comp.Gen Map} {c : Straight Map} (hG : GXD (keyDK fun _ => false) g (flattenNeed ned))
    (h : finPes ring pes ned o g = some c) : Opt.DefOnceR c.blocks := by
  have du : ∀ {g : Comp.Gen Map} {l : List Nat}, GXD (keyDK fun _ => false) g l → DefUniq g.blocks := fun {g l} G =>
    (du_of_gxd (gxd_sub (ro := l) (gxd_defD_keyList G) fun y => by simp only [List.count_append]; omega)).1
  cases pes with
  | none => exact defOnceR_finPes_none (du hG) (keyDefFree_of_gxd hG).1 h
  | some bp =>
    obtain ⟨b, np⟩ := bp
    unfold finPes at h
    obtain ⟨⟨⟨nd, first⟩, g'⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
    have G := gxd_of_kurT (kd_coerceSoftM (dAx_keyDK fun _ => false) b (ring b) np ned o) (X := fun _ => [])
      trivial e (by simpa using hG)
    exact defOnceR_finPes_none (ring := ring) (g := g') (du G) (keyDefFree_of_gxd G).1 h

/-- **`DefOnceR` of the n-ary soft straight, at every `pes`** (track K1b; before, at no pessimization)
from the count of `+soft-done` (`SoftDoneCnt`, track O47: `softDoneCnt_of` from `tapS` listing the
map's entries once and the named per-entry facts `SoftCntSt` where `+soft-done` starts) and
`BakeRegs` of the `bake` (`bakeRegs_bakeNeed` at the instance): the potential over `keyDK` of the
residual need at the state handed to `finPes` (`gxd_finStages`), then `defOnceR_finPes`. -/
theorem defOnceR_finishLFCS2 [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hC : SoftCntSt (S := S) (Map := Map) env snd nm ord less) (hB : BakeRegs bake)
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c) : Opt.DefOnceR c.blocks := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', g4, hs, hp⟩ := finState_of h
  exact defOnceR_finPes (gxd_finStages (softDoneCnt_of hT hN hC) hB hs) hp

/-- **`defOnceR_finishLFCS2` at the glue's instance** (the treaps, `TreapMap.tap`): `tapS` is a
theorem there (`mem_tap`, `tap_keys_nodup`), so the soft count rests on `SoftCntSt` only. -/
theorem defOnceR_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (Compiler.TreapMap Hoon.mugF)}
    (hC : SoftCntSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less) (hB : BakeRegs bake)
    (h : finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake pes = some c) :
    Opt.DefOnceR c.blocks :=
  defOnceR_finishLFCS2 (fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => tap_keys_nodup m)
    hC hB h

/-- **`KeyDefFree` at every `FinState` on treaps** (track K1; for `downPar_finishLFCS2` and the
`TotInv` below): from `SoftCntSt` and `BakeRegs`. -/
theorem keyDefFree_finState_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)}
    (hC : SoftCntSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less) (hB : BakeRegs bake) :
    ∀ g4 : Comp.Gen (Compiler.TreapMap Hoon.mugF), FinState (S := S) env snd Compiler.TreapMap.tap nm ord less bake g4 →
      KeyDefFree g4.cond g4.blocks :=
  fun _ hF => keyDefFree_finState (softDoneCnt_treap hC) hB hF

#check @keyFree_of_keyDefFree
#check @defOnceR_finPes_none
#check @defOnceR_finishLFCS2
#check @defOnceR_finishLFCS2_treap
#check @keyList
#check @gxd_defD_keyList
#check @gxd_keyDK_of_keyList
#check @gxd_finStages
#check @keyDefFree_finState
#check @keyDefFree_finState_treap
#check @flattenNeed_both
#check @kd_coerceSoftW
#check @kd_coerceSoftM
#check @defOnceR_finPes
#print axioms defOnceR_finPes
#print axioms keyDefFree_finState_treap
#print axioms defOnceR_finishLFCS2
#print axioms defOnceR_finishLFCS2_treap

end Raw
end SkaModel

namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {S : Type} [Comp.HoonSet S]

/-- **`TotInv` of the n-ary soft straight on treaps**: `Acyclic` (from `StInv`), `NoLti`, `ParNodup`
(from `KeyFree` and the theorems `CoerceOK` and `SoftReqEnd`) and `PassOK` (from `DownPar`) are theorems;
`DefFirst`, `DownPar` are asked.  Track K1: `KeyFree` at every `FinState` is a theorem from the named
premise `SoftCntSt` (O47's) and `BakeRegs` of the `bake` (`keyDefFree_finState_treap`), and so is
`DefOnceR` at no pessimization; track K1b: and at every `pes` (`defOnceR_finishLFCS2_treap`). -/
theorem totInv_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hC : Raw.SoftCntSt (S := S) (Map := TreapMap mugF) env snd nm ord less) (hB : BakeRegs bake)
    (hD : Opt.DefFirst c.blocks) (hW : Opt.DownPar c.blocks) : Opt.TotInv c.blocks := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  have hK : ∀ g4 : Gen (TreapMap mugF), Raw.FinState (S := S) env snd TreapMap.tap nm ord less bake g4 → Raw.KeyFree g4 :=
    fun g4 hF => Raw.keyFree_of_keyDefFree (Raw.keyDefFree_finState_treap hC hB g4 hF)
  have hP := Raw.parNodup_finishLFCS2 (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) hK h
  exact Opt.totInv_iff.mpr ⟨hP, Opt.downPar_passOK hW, hI.acyclic, hW, hD, finishLFCS2_noLti h,
    Raw.defOnceR_finishLFCS2_treap hC hB h⟩

/-- **`OptTotal` of the n-ary soft straight on treaps** (`optTotal_of_inv` at
`stInv_finishLFCS2_treap` and `totInv_finishLFCS2_treap`). -/
theorem optTotal_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (TreapMap mugF)}
    (h : finishLFCS2 (S := S) env snd TreapMap.tap nm ord less bake pes = some c)
    (hC : Raw.SoftCntSt (S := S) (Map := TreapMap mugF) env snd nm ord less) (hB : BakeRegs bake)
    (hD : Opt.DefFirst c.blocks) (hW : Opt.DownPar c.blocks) (hR : ReadsLoop (Ana.pickR FinMap) c.nargs c.blocks) :
    OptTotal c := by
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  exact optTotal_of_inv hI (totInv_finishLFCS2_treap h hC hB hD hW) hR

#check @totInv_finishLFCS2_treap
#check @optTotal_finishLFCS2_treap
#print axioms totInv_finishLFCS2_treap
#print axioms optTotal_finishLFCS2_treap

end Compiler
end Formalization
