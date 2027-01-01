import proofs.Link.Compile.ManyFinNock
import proofs.Link.Compile.MemSweep
import proofs.Link.Compile.MemOpen
import proofs.Link.Compile.LeafDoor
import proofs.generated.Link.CoerceSoft.SecondFact

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `memberDone` at a bell WITH an entry, opened into the member step

The counterpart of `MemLink.lean`, `MemModel.lean`, `MemOpen.lean` at a bell that has an entry in `map-local` (the
roll of `final &`: the sweeps left a shape for every member).

* `memDoneP_compileSccContext`: `memDoneP_run` (`ManyFinNock.lean`) at the pill's core.  The two arms that `memDone_compileSccContext` does
  not read: `+msg-need-ord-kept` (358254 of `compileSccContext`, `compileSccContext_mok` of `MemSweep.lean`) and `+coerce-soft` (3070 of
  the door: `door_cs_at`, `door_cs_fast`).
* `cs_run`: **`+coerce-soft` on the door of `member`**, by its row (`Gen.CoerceSoft`, closed).
* `memDoneP_steps`: on the model's states, the callees with a row proved (`MemRows.lean`, `mok_run`).
* `memDoneP_open`: from ONE equation of the model, `memberDone env snd b nm keep was (some s.need) NeedOrd.none =
  some o` (`proofs/Model/Ska/Member.lean`), the roll gate of `final` returns
  `[(put m b o.str) cache(sureSet c2 b o.sur)]`.

Of the Nock there is left what `memDone_open` leaves (`hi`, `hr`, `hT3`, `hT4`, `hT5`) and `hCS`, the text of
`+coerce-soft` at the door (proved by `cs_run` at the instance of the poke). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The arm `+coerce-soft` of the door -/

theorem door_cs_at (x : Noun) : slot? 3070 (C memBat x) = some (doorArm 2046) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans
    (doorArm_get 2046 (by unfold memBat; kernel_rfl))

theorem door_cs_fast : FastArm (doorArm 2046) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl

/-- The formula of the gate of `+coerce-soft:comp`. -/
noncomputable def csFol : Noun := fastBody (doorArm 2046)

theorem csFol_eq : csFol = Gen.CoerceSoft.formula17 := by unfold csFol fastBody doorArm memBat; kernel_rfl

set_option maxRecDepth 100000 in
theorem cs_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.CoerceSoft.store Gen.CoerceSoft.coerce_soft_context
      (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

theorem memPay_s223 (scN lsN jhN mlN bN : Noun) : slot? 223 (memPay scN lsN jhN mlN bN) = some bN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

/-- **`+coerce-soft` on the door of `member`**, at the state whose `call.cole` is `j.cole`; `mi` is `mine.gen`, the shape that `+soft-back` returns the product in. -/
theorem cs_run (g : Gen (TreapMap mugF)) (cN sfN spN soN scN codeN callsN jhN mlN : Noun) (mi : Rets) (j : JX FinMap Total.Regs)
    (pend : Noun) (b : Bell) (np : NeedOrd) (ned : Need) (o : Nat) (hrun : g.drop = false)
    (r : (Need × Nat) × Gen (TreapMap mugF)) (h : coerceSoftM mi b (Treap.get j.cole b) np ned o g = some r)
    (gul : Noun) (tr : Trace) :
    minkR rpLib gul tr (C csFol (C (C np.toNoun (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0))
        (C (A 0) (A o)))))
        (memDoorK (genNoun g (C cN (C sfN (C spN (C soN mi.toNoun))))) scN (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) jhN mlN b.toNoun))) csFol =
      some (Tone.zero (C (C (A 1954047342) (C (C (C (needNoun r.1.1) (A 0)) (A 0)) (C (A 0) (A r.1.2))))
        (genNoun r.2 (C cN (C sfN (C spN (C soN mi.toNoun))))))) := by
  rw [csFol_eq]
  unfold memDoorK
  exact Gen.CoerceSoft.«s6/comp/$/coerce-soft».link rpLib g (cs_fits g _ _ _ _ _ _ hrun) np (ned, o) hrun
    (pay_layer2 _ _ _ _ _) (pay_layer1 _ _ _ _ _) j.cole b (memPay_s6846 _ _ _ _ _ _ j pend) (memPay_s223 _ _ _ _ _)
    mi (by simp [slot?, axisPath, axisPathFuel, slotAtPath]) r h gul tr

/-! ## The gate of the roll at the pill's core -/

/-- **`memDoneP_run` at the pill's core.**  Beside the hypotheses of `memDone_compileSccContext`: `hm`, the product of
`+msg-need-ord-kept` on the new shape and the need of the entry; `ht` only where the two are one; `hq`, the
products of `+coerce-soft` and of `+to-straight` behind it, where they differ. -/
theorem memDoneP_compileSccContext (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (s : Straight TM) (hprev : Treap.get mN b = some s) (cN : Noun) (c2 : CacheX)
    (sur nnew np : NeedOrd) (str : Straight TM) (dn kd F scN lsN jhN crest0 : Noun) (imm : List (Nat × Noun))
    {nmN c1N nexN gen1N nedFN snedN slokN lazR oN g1 g2 g3 g4 g5 g6 g7 gR bnedN sordN gen3N gen4N gen5N heldN helN freN retsN mineN kpN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C cape.toNoun dat) b.fol) (C (A 1) (A 1))) (C by.battery (C heldN layer2))))
      by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C cape.toNoun dat) b.fol) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hi : nock (C inlFol (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) compileSccContext)) inlFol = some (C nmN c1N))
    (hr : nock (C runFol (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
      (memDoorK (memGen0 c1N mineN) scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) runFol = some (C nexN gen1N))
    (hk : nock (C colFol (C (C nexN (C (C cape.toNoun helN) freN))
      (memDoorK gen1N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) colFol =
      some (C (C nedFN (C (C (C snedN slokN) lazR) oN))
        (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))))
    (hb : nock (C bakFol (C (C nedFN (C cape.toNoun dat)) compileSccContext)) bakFol =
      some (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)))
    (hn3 : nock (C ntoFol (C snedN compileSccContext)) ntoFol = some sordN)
    (hn4 : nock (C ntoFol (C bnedN compileSccContext)) ntoFol = some nnew.toNoun)
    (hs : nock (C surFol (C (C (C sordN slokN) cape.toNoun) compileSccContext)) surFol = some sur.toNoun)
    (hl : nock (C clFol (C (C nedFN (C oN (C (C (C snedN slokN) lazR) cape.toNoun)))
      (memDoorK (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))
        scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) clFol = some gen3N)
    (hd : nock (memDoorK gen3N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)) sdFol = some gen4N)
    (ha : nock (C aoFol (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (memDoorK gen4N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) aoFol = some gen5N)
    (hm : nock (C mokFol (C (C nnew.toNoun (C s.need.toNoun (C cape.toNoun helN))) compileSccContext)) mokFol = some kpN)
    (hh : nock (C hoFol (C (C kpN freN) compileSccContext)) hoFol = some np.toNoun)
    (ht : np = nnew → nock (C tsFol (C (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN)))
      (memDoorK gen5N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) tsFol = some (Straight.toNoun str))
    (hq : np ≠ nnew → ∃ coN gen6N : Noun,
      nock (C csFol (C (C np.toNoun (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))))
        (memDoorK gen5N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) csFol = some (C coN gen6N) ∧
      nock (C tsFol (C coN (memDoorK gen6N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) tsFol =
        some (Straight.toNoun str)) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) compileSccContext) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))) :=
  memDoneP_run compileSccContext_layer2 b cape dat hless keep mN s hprev cN c2 sur nnew np str dn kd F scN lsN jhN crest0 imm
    (pay := memPay scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol))
    hls hhg hrs hmn compileSccContext_comp (plainArm_nock compArm_plain compileSccContext) (compGate_run _ compileSccContext)
    compileSccContext_inl (fastArm_nock inlArm_fast compileSccContext) hi
    door_run_at (fun _ => fastArm_nock door_run_fast _) hr
    door_col_at (fun _ => fastArm_nock door_col_fast _) hk
    compileSccContext_bak (fastArm_nock bakArm_fast compileSccContext) hb
    compileSccContext_nto (fastArm_nock ntoArm_fast compileSccContext) hn3 hn4
    compileSccContext_sur (plainArm_nock surArm_plain compileSccContext) hs
    door_cl_at (fun _ => fastArm_nock door_cl_fast _) hl
    door_sd_at hd
    door_ao_at (fun _ => fastArm_nock door_ao_fast _) ha
    compileSccContext_mok (plainArm_nock mokArm_plain compileSccContext) hm
    compileSccContext_ho (plainArm_nock hoArm_plain compileSccContext) hh
    door_ts_at (fun _ => fastArm_nock door_ts_fast _) ht
    door_cs_at (fun _ => fastArm_nock door_cs_fast _) hq

/-! ## On the model's states -/

/-- **The member step at a bell with an entry, on the model's states.**  `np` is the model's
`+msg-need-ord-kept` of the new shape (`needToOrd bak.1`) and the need of the entry. -/
theorem memDoneP_steps (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (s : Straight TM) (hprev : Treap.get mN b = some s) (cN : Noun) (c2 : CacheX)
    (dn kd F scN lsN jhN crest0 : Noun) {nmN c1N : Noun} {hel fre : Cape} {mi : Rets}
    (hheld : HeldRead lsN (C (C cape.toNoun dat) b.fol) (hel, fre))
    (hrets : RetsRead c1N (C (C cape.toNoun dat) b.fol) mi)
    (nex : NextL LS) (s1 : GenSf (TreapMap mugF)) (nedF : Need) (g2 : Gen (TreapMap mugF))
    (bak : Need × List (Nat × Noun)) (sur np : NeedOrd) (s3 : GenSf (TreapMap mugF)) (g3 g4 : Gen (TreapMap mugF))
    (str : Straight TM)
    (hd1 : s1.g.drop = false) (hd3 : g3.drop = false)
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hbak : bakeGo nedF (Sock.mk cape dat) [] = some bak)
    (hsur : sureOfS (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (himm : addOps nex.th.there (bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4))
    (hnp : ((msgOrdKept (needToOrd bak.1) s.need ⟨cape, hel⟩).bind fun k => heldOut k fre) = some np)
    (hi : nock (C inlFol (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) compileSccContext)) inlFol = some (C nmN c1N))
    (hr : nock (C runFol (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
        (memDoorK (memGen0 c1N mi.toNoun) scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) runFol =
      some (C (nextNoun nex) (genSfNoun s1 (Frame.cacheNoun c2) (C (A 0) mi.toNoun))))
    (hl : nock (C clFol (C (C (needNoun nedF) (C (A nex.th.there) (C (lazyNoun nex.laz) cape.toNoun)))
        (memDoorK (genSfNoun ⟨g2, s1.soft, s1.sofp⟩ (Frame.cacheNoun c2) (C (A 0) mi.toNoun)) scN lsN jhN (mapN mN)
          (C (C cape.toNoun dat) b.fol)))) clFol = some (genSfNoun s3 (Frame.cacheNoun c2) (C (A 0) mi.toNoun)))
    (hd : nock (memDoorK (genSfNoun s3 (Frame.cacheNoun c2) (C (A 0) mi.toNoun)) scN lsN jhN (mapN mN)
        (C (C cape.toNoun dat) b.fol)) sdFol =
      some (genNoun g3 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun))))
    (ht : np = needToOrd bak.1 →
      nock (C tsFol (C (C (A 1954047342) (C (C (C (needNoun bak.1) (A 0)) (A 0)) (C (A 0) (A nex.th.there))))
        (memDoorK (genNoun g4 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun))) scN lsN jhN (mapN mN)
          (C (C cape.toNoun dat) b.fol)))) tsFol = some (Straight.toNoun str))
    (hq : np ≠ needToOrd bak.1 → ∃ coN gen6N : Noun,
      nock (C csFol (C (C np.toNoun (C (A 1954047342) (C (C (C (needNoun bak.1) (A 0)) (A 0))
          (C (A 0) (A nex.th.there)))))
        (memDoorK (genNoun g4 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun))) scN lsN jhN (mapN mN)
          (C (C cape.toNoun dat) b.fol)))) csFol = some (C coN gen6N) ∧
      nock (C tsFol (C coN (memDoorK gen6N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) tsFol =
        some (Straight.toNoun str)) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) compileSccContext) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))) := by
  obtain ⟨heldN, hls, hhg⟩ := hheld
  obtain ⟨retsN, hrs, hmn⟩ := hrets
  obtain ⟨kp, hkp, hho⟩ := Option.bind_eq_some_iff.mp hnp
  have hk := col_run s1.g (Frame.cacheNoun c2) (HoonMap.toNoun softCallNoun s1.soft)
    (HoonMap.toNoun softPartNoun s1.sofp) mi.toNoun scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol) nex ⟨cape, hel⟩ fre hd1 _ hcol
  have hb := bak_run nedF (Sock.mk cape dat) bak hbak
  have hs := sur_run ⟨needToOrd nex.laz.sure.ned, nex.laz.sure.lok⟩ cape sur hsur
  have ha := ao_run g3 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) mi.toNoun)) scN lsN jhN (mapN mN)
    (C (C cape.toNoun dat) b.fol) nex.th.there _ hd3 _ himm
  rw [immList_eq] at ha
  exact memDoneP_compileSccContext b cape dat hless keep mN s hprev cN c2 sur (needToOrd bak.1) np str dn kd F scN lsN jhN
    crest0 bak.2 hls hhg hrs hmn hi hr hk hb (nto_run nex.laz.sure.ned) (nto_run bak.1) hs hl hd ha
    (mok_run (needToOrd bak.1) s.need ⟨cape, hel⟩ kp hkp) (ho_run kp fre np hho) ht hq

/-! ## `+coerce-soft` keeps the mode of `gen` -/

/-- The tries of `+coerce-soft` keep the mode of `gen`. -/
theorem coerceTry_drop (fail : Nat) : ∀ (req : List (Nat × Need)) (k : Nat) {g : Gen (TreapMap mugF)}
    {r : Nat × Gen (TreapMap mugF)}, coerceTry fail req k g = some r → r.2.drop = g.drop := by
  intro req
  induction req with
  | nil => intro k g r h; simp [coerceTry, pure, StateT.pure] at h; subst h; rfl
  | cons p l ih =>
    intro k g r h
    simp only [coerceTry, bind, StateT.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k', g'⟩, h1, h2⟩ := h
    exact (ih k' h2).trans ((keepsDrop_monoTryCallH _ _ _ _).keeps _ _ h1)

/-- **`+coerce-soft` at the mode `%run` leaves the mode `%run`** (the state at which the member step calls
`+to-straight` after it, text T5). -/
theorem coerceSoftM_run {mine : Rets} {b : Bell} {rin : Option Ring} {np : NeedOrd} {ned : Need} {o : Nat}
    {g : Gen (TreapMap mugF)} {r : (Need × Nat) × Gen (TreapMap mugF)} (hd : g.drop = false)
    (h : coerceSoftM mine b rin np ned o g = some r) : r.2.drop = false := by
  obtain ⟨nd, req, kon, g1, body, g1', -, -, -, hd1, hc⟩ := coerceSoftM_cases hd h
  rcases hc with ⟨-, rfl⟩ | ⟨p, l, ws, kon', rub, g2, fail, g3, first, g4, -, -, -, -, hd3, h4, rfl⟩
  · exact hd1
  · exact (coerceTry_drop fail _ _ h4).trans hd3

/-- `need-new` of the record of `member` is `+need-to-ordered` of the baked need (Hoon 4212). -/
theorem memberRes_needNew {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {cape hel fre : Cape} {dat : Noun}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm (Sock.mk cape dat) hel fre = some (r, st)) :
    r.needNew = needToOrd r.bak.1 := by
  unfold memberRes at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨nex, g1⟩, -, ⟨⟨nedF, laz, o⟩, g2⟩, -, bak, -, sur, hs, rfl, -⟩ := h
  rfl

/-- **The member step from the model's `memberDone`**, at a bell with the entry `s` in `map-local`. -/
theorem memDoneP_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (hel fre : Cape) (keep : Bool)
    (was : Option NeedOrd) (o : MemOut TM)
    (mN : FinMap Bell (Straight TM)) (s : Straight TM) (hprev : Treap.get mN b = some s)
    (ho : memberDone env snd b nm hel fre keep was (some s.need) NeedOrd.none = some o)
    (cN : Noun) (c2 : CacheX)
    (hwas : Treap.get c2.rest.sure b = was)
    (dn kd F scN lsN jhN crest0 : Noun) {nmN c1N : Noun}
    (hheld : HeldRead lsN b.toNoun (hel, fre)) (hrets : RetsRead c1N b.toNoun env.mine)
    (nex : NextL LS) (s1 : GenSf TM)
    (hrunM : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hi : nock (C inlFol (C (C b.toNoun (C lsN (C jhN cN))) compileSccContext)) inlFol = some (C nmN c1N))
    (hr : nock (C runFol (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
        (memDoorK (memGen0 c1N env.mine.toNoun) scN lsN jhN (mapN mN) b.toNoun))) runFol =
      some (C (nextNoun nex) (genSfNoun s1 (Frame.cacheNoun c2) (C (A 0) env.mine.toNoun))))
    (hT3 : ∀ (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) (g : GenSf TM) (cN : Noun), g.g.drop = false →
      ∀ r, coerceLazyLS ned less o laz g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C clFol (C (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
          (memDoorK (genSfNoun g cN (C (A 0) env.mine.toNoun)) scN lsN jhN (mapN mN) b.toNoun))) clFol =
          some (Tone.zero (genSfNoun r.2 cN (C (A 0) env.mine.toNoun))))
    (hT4 : ∀ (g : GenSf TM) (cN : Noun), g.g.drop = false →
      ∀ g', softDone (softEmit env.mine) TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (memDoorK (genSfNoun g cN (C (A 0) env.mine.toNoun)) scN lsN jhN (mapN mN) b.toNoun) sdFol =
          some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (C (A 0) env.mine.toNoun)))))
    (hT5 : ∀ (g : Gen TM) (fr : Noun) (ned : Need) (o : Nat), g.drop = false →
      ∀ s, toStraightF g.cond g.blocks ned o = some s → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C tsFol (C (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0)) (C (A 0) (A o))))
          (memDoorK (genNoun g fr) scN lsN jhN (mapN mN) b.toNoun))) tsFol =
          some (Tone.zero (Straight.toNoun s)))
    (hCS : ∀ (g : Gen TM) (cN sfN spN : Noun) (np : NeedOrd) (ned : Need) (o : Nat), g.drop = false →
      ∀ r, coerceSoftM env.mine b (env.ring b) np ned o g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C csFol (C (C np.toNoun (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0))
            (C (A 0) (A o)))))
          (memDoorK (genNoun g (C cN (C sfN (C spN (C (A 0) env.mine.toNoun))))) scN lsN jhN (mapN mN) b.toNoun))) csFol =
          some (Tone.zero (C (C (A 1954047342) (C (C (C (needNoun r.1.1) (A 0)) (A 0)) (C (A 0) (A r.1.2))))
            (genNoun r.2 (C cN (C sfN (C spN (C (A 0) env.mine.toNoun)))))))) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) compileSccContext) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b o.str)) (Frame.cacheNoun (sureSet c2 b o.sur))) := by
  have hd1 : s1.g.drop = false := runModel_drop_gen0 env snd nm nex s1 hrunM
  unfold memberDone at ho
  cases hless : b.less with
  | void => rw [hless] at ho; cases ho
  | mk cape dat =>
    rw [hless] at ho
    simp only at ho
    obtain ⟨⟨r, st⟩, hres, hfin⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨np, hnp, hfin2⟩ := Option.bind_eq_some_iff.mp hfin
    obtain ⟨str, hfs, rfl⟩ := Option.map_eq_some_iff.mp hfin2
    have hsur := RunSpec.Drv.memberRes_surEq hres
    have hnn := memberRes_needNew hres
    obtain ⟨nex', s1', g2, hrun', hcol, hbak, hlaz, hoo, rfl⟩ := memberRes_steps hres
    rw [hlaz] at hsur
    rw [hrunM] at hrun'
    cases hrun'
    rw [hnn] at hnp hfs
    obtain ⟨s3, g3, g4, hco, hdn, himm, hfp⟩ := finishS_steps hfs
    rw [hlaz, hoo] at hco
    rw [hoo] at himm hfp
    have hless' : b.less = Sock.mk cape dat := hless
    have hbak' : bakeNeed r.nedFinal b.less = some r.bak := by rw [hless']; exact hbak
    -- the states of the compile, as a record
    let St : MemberSteps env snd b nm (if np = needToOrd r.bak.1 then Option.none else some np) str :=
      { cape := cape, dat := dat, hel := hel, fre := fre, nex := nex, s1 := s1, nedF := r.nedFinal, g2 := g2, bak := r.bak, s3 := s3,
        g3 := g3, g4 := g4, less := hless', run := hrunM, col := hcol, bake := hbak', coerce := hco, done := hdn,
        imm := himm, fin := hfp }
    have hg2 : g2.drop = false := by
      have e : g2 = { s1.g with re := g2.re } := St.alloc.1
      rw [e]
      exact hd1
    have hd3s : s3.g.drop = false := (St.run_to_done.2.1).trans hd1
    have hd3 : g3.drop = false := ((softDone_keeps TreapMap.tap hdn).2).trans hd3s
    have hd4 : g4.drop = false := (drop_of himm).trans hd3
    have hbN := bell_toNoun hless'
    rw [hbN] at hi hr hT3 hT4 hT5 hCS hheld hrets
    have hl := nock_of_minkR (hT3 r.nedFinal cape nex.th.there nex.laz ⟨g2, s1.soft, s1.sofp⟩ (Frame.cacheNoun c2)
      hg2 ((), s3) hco (A 0) [])
    have hd := nock_of_minkR (hT4 s3 (Frame.cacheNoun c2) hd3s g3 hdn (A 0) [])
    have key := memDoneP_steps b cape dat hless' keep mN s hprev cN c2 dn kd F scN lsN jhN crest0 hheld hrets nex s1
      r.nedFinal g2 r.bak r.sur np s3 g3 g4 str hd1 hd3 hcol hbak hsur himm hnp hi hr hl hd
      (fun e => by
        rw [ite_eq_left e] at hfp
        exact nock_of_minkR (hT5 g4 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) env.mine.toNoun)) r.bak.1 nex.th.there
          hd4 str hfp (A 0) []))
      (fun e => by
        rw [ite_eq_right e] at hfp
        obtain ⟨⟨⟨nd, first⟩, g5⟩, hcs, hts⟩ := Option.bind_eq_some_iff.mp hfp
        exact ⟨_, _,
          nock_of_minkR (hCS g4 (Frame.cacheNoun c2) (HoonMap.toNoun softCallNoun s3.soft) (HoonMap.toNoun softPartNoun s3.sofp) np r.bak.1 nex.th.there
            hd4 _ hcs (A 0) []),
          nock_of_minkR (hT5 g5 (softFrame s3.soft s3.sofp (Frame.cacheNoun c2) (C (A 0) env.mine.toNoun)) nd first
            (coerceSoftM_run hd4 hcs) str hts
            (A 0) [])⟩)
    rw [hwas] at key
    exact key

end Formalization.Link
