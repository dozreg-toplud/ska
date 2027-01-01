import proofs.Link.Compile.MemShape

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of `member` at `%done` at a bell WITH an entry in `map-local`

The roll of `final &` behind the sweeps of a class with several members (Hoon 4306, 4424) runs `(member b %done & m ~
c)` at a bell that the sweeps left an entry `[need 0 ~]` for.  `memDone_run` (`MemNock.lean`) runs the gate at `%done`
at a bell with NO entry; `memSomeS_run` (`MemShape.lean`) runs the branch of a previous entry outside `%done`.  Here
the same branch (`memSomeBr`, whose literal is `memSomeL`) is run at `%done`, with the part of `finish` that was kept
whole (`memFinSoftBr`: the pessimized shape, `+coerce-soft`), a literal noun written by a script from the dump's
formula and tied to the part by the kernel (`memFinSoftBr_eq`).

```hoon
=/  finish  |=  pessimized=(unit need-ordered)
  ?.  done  ..
  =.  gen  (~(coerce-lazy comp gen) ned-final o laz cape.less.b)
  =.  gen  ~(soft-done comp gen)
  =.  gen  (~(add-ops comp gen) o (turn imm.bak |=([r=@uvre v=*] [%imm v r])))
  =/  res=next-resolved  [%next [[ned.bak ~] ~] ~ o]
  ?~  pessimized  (~(to-straight comp gen) res)
  =^  coerced=next-resolved  gen  (~(coerce-soft comp gen) u.pessimized res)   ::  memFinishD_soft
  (~(to-straight comp gen) coerced)
?~  s-previous=(~(get by map-local) b)  ..                                     ::  memTailD_run (up to the test)
=/  need-pessimized  (msg-need-ord-kept need-new need.u.s-previous cape.less.b)
:+  |(moved !=(need-pessimized need.u.s-previous))                             ::  memSomeD_run
  (~(put by map-local) b ?:(=(need-pessimized need-new) (finish ~) (finish `need-pessimized)))
cache
```

* **`memFinishD_soft`**: the body of `finish` at `%done` with a pessimized shape: where `+coerce-lazy`,
  `+soft-done`, `+add-ops`, `+coerce-soft` (arm 3070 of the door) and `+to-straight` return, the straight of
  `+to-straight` on the coerced `next`.
* **`memTailD_run`**: the tail at `%done` up to the test of a previous entry (`was`, `.sur` as it is kept:
  `keptSur true keep`, the write of `sure.cache` at `b`, `moved`, the gate `finish`, the read of `map-local`): an
  equation of `Option Noun`.  At `%done` the tail never calls `+meet-sure`.
* **`memSomeD_run`**: the branch of a previous entry at `%done`: `chg`, the map with the product of `finish` put at
  `b`, the cache.  The product of `finish` enters as two hypotheses (`(finish ~)` where the pessimized shape is
  the new one, `(finish `np)` where it is not).
* **`memDoneP_run`**: the three composed through `finG` behind the front `memPre_run`: the gate of the roll of `final`
  at a bell with an entry.

The debug assertion of this branch (Hoon 4279 to 4284) is not in the formula (`7 [0 1]` in `memSomeL`), so the branch
has no crash site of its own.  Every callee is a hypothesis in plain `nock` on nouns, as in `MemNock.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Formalization.Link.Gen.CompileScc

section SoftParts

/-- The part at axis 290536219160924092415 of `csiMemBody`. -/
def memFinSoftL : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 3070) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 4094)) (C (A 9) (C (A 764894) (C (A 10) (C (C (A 6) (C (A 0) (A 2046))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2))))))))))))))))

end SoftParts

/-- The part of `finish` at a pessimized shape is the literal (kernel). -/
theorem memFinSoftBr_eq : memFinSoftBr = memFinSoftL := by unfold memFinSoftBr; kernel_rfl

/-- **The body of `finish` at `%done` with a pessimized shape** (Hoon 4247 to 4260), on its core: where the five
arms of the door return, the straight of `+to-straight` on the `next` that `+coerce-soft` made. -/
theorem memFinishD_soft {outC bat pay : Noun} (hl2 : slot? 65535 outC = some layer2)
    (fb npN movedN surN' wasN nnewN lazN nedFN bnedN oN surN gen2N nmN s0 lfN mb modeN keepN mlN topN c3N capeN datN folN
      dn kd F sam : Noun) (imm : List (Nat × Noun)) (strN : Noun)
    {clA clF clS gen3N sdA gen4N aoA aoF aoS gen5N csA csF csS coN gen6N tsA tsF tsS : Noun}
    (hl1 : ∀ x, slot? 24062 (C bat x) = some clA)
    (hl2' : ∀ g, nock (C bat (C g pay)) clA = some (C clF (C clS (C bat (C g pay)))))
    (hl3 : nock (C clF (C (C nedFN (C oN (C lazN capeN))) (C bat (C gen2N pay)))) clF = some gen3N)
    (hd1 : ∀ x, slot? 5628 (C bat x) = some sdA)
    (hd3 : nock (C bat (C gen3N pay)) sdA = some gen4N)
    (ha1 : ∀ x, slot? 382459 (C bat x) = some aoA)
    (ha2 : ∀ g, nock (C bat (C g pay)) aoA = some (C aoF (C aoS (C bat (C g pay)))))
    (ha3 : nock (C aoF (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (C bat (C gen4N pay)))) aoF = some gen5N)
    (hq1 : ∀ x, slot? 3070 (C bat x) = some csA)
    (hq2 : ∀ g, nock (C bat (C g pay)) csA = some (C csF (C csS (C bat (C g pay)))))
    (hq3 : nock (C csF (C (C npN (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))))
      (C bat (C gen5N pay)))) csF = some (C coN gen6N))
    (ht1 : ∀ x, slot? 764894 (C bat x) = some tsA)
    (ht2 : ∀ g, nock (C bat (C g pay)) tsA = some (C tsF (C tsS (C bat (C g pay)))))
    (ht3 : nock (C tsF (C coN (C bat (C gen6N pay)))) tsF = some strN) :
    nock (C fb (C (C (A 0) npN) (C movedN (C surN' (C wasN (C (C nnewN (C lazN (C nedFN
        (C (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)) (C oN surN)))))
      (C gen2N (C nmN (C (C bat (C s0 pay)) (C lfN (C (A 0) (C mb (C (C (C (C capeN datN) folN)
        (C modeN (C keepN (C mlN (C topN c3N))))) (memCtxN dn kd F sam outC)))))))))))))) memFinishF = some strN := by
  have hturn : ∀ bc, nock (C turn.battery (C (C (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)
      (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 13)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) bc))) layer2)) turn.battery =
      some (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm) := fun bc =>
    nock_of_minkR (turn_link rpLib (fun x : Nat × Noun => C (A x.1) x.2)
      (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm _ _ bc (A 0) []
      (fun x _ => by simp [nock_exec]))
  unfold memFinishF memCtxN
  rw [memFinSoftBr_eq]
  unfold memFinSoftL
  generalize listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm = immN at *
  generalize listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm = opsN at *
  simp [nock_exec, eqCode, hl2, hl1, hl2', hl3, hd1, hd3, ha1, ha2, ha3, hq1, hq2, hq3, ht1, ht2, ht3, turn.arm_at,
    turn_arm, hturn]

/-! ## The tail at `%done` -/

/-- The subject of `member` behind the record `res` and `gen`, at `%done` (the flag `done` is `&`). -/
def memSubjD (resN gen2N nmN D0 lfN mb bN mdN keepN mlN topN cacheN ctx : Noun) : Noun :=
  C resN (C gen2N (C nmN (C D0 (C lfN (C (A 0) (C mb (C (C bN (C mdN (C keepN (C mlN (C topN cacheN))))) ctx)))))))

/-- **The tail of `member` at `%done` up to the test of a previous entry** (Hoon 4215 to 4268): `was`, `.sur` as
it is kept (`keptSur true keep`: what was found before at `keep` `&`), the write of `sure.cache` at `b`, `moved`,
the gate `finish`, and the read of `map-local` at `b` (`sprevN`).  An equation of `Option Noun`. -/
theorem memTailD_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (b : Bell) (keep : Bool) (c2 : CacheX) (sur : NeedOrd)
    (nnewN lazN nedFN bakN oN gen2N nmN D0 lfN mb mdN mlN topN dn kd F sam sprevN : Noun)
    (hgetm : nock (C by.get.battery (C b.toNoun (C by.battery (C mlN layer2)))) by.get.battery = some sprevN) :
    nock (C (C nnewN (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) (C gen2N (C nmN (C D0 (C lfN (C (A 0) (C mb
        (C (C b.toNoun (C mdN (C (flag keep) (C mlN (C topN (Frame.cacheNoun c2))))))
          (memCtxN dn kd F sam outC))))))))) memTailF =
      nock (C sprevN (C (C memFinishF (C (A 0)
          (memS3 (flag (keptSur true keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none))
            (keptSur true keep (Treap.get c2.rest.sure b) sur).toNoun
            (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b))
            (memSubjD (C nnewN (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) gen2N nmN D0 lfN mb b.toNoun mdN
              (flag keep) mlN topN
              (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))
              (memCtxN dn kd F sam outC)))))
          (memS3 (flag (keptSur true keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none))
            (keptSur true keep (Treap.get c2.rest.sure b) sur).toNoun
            (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b))
            (memSubjD (C nnewN (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) gen2N nmN D0 lfN mb b.toNoun mdN
              (flag keep) mlN topN
              (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))
              (memCtxN dn kd F sam outC)))))
        (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C memNoneBr memSomeBr))) := by
  have hget : nock (C by.get.battery (C b.toNoun (C by.battery (C (FinMap.toNoun NeedOrd.toNoun c2.rest.sure)
      layer2)))) by.get.battery = some (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b)) :=
    nock_of_minkR (getByT_link rpLib NeedOrd.toNoun c2.rest.sure b (A 0) [])
  have hput : ∀ v : NeedOrd, nock (C by.put.battery (C (C b.toNoun v.toNoun) (C by.battery
      (C (FinMap.toNoun NeedOrd.toNoun c2.rest.sure) layer2)))) by.put.battery =
      some (FinMap.toNoun NeedOrd.toNoun (Treap.put c2.rest.sure b v)) := fun v =>
    nock_of_minkR (putByT_link rpLib NeedOrd.toNoun c2.rest.sure b v (A 0) [])
  have hput1 := hput sur
  rw [flag_bne_noun]
  unfold memS3 memSubjD memCtxN
  simp only [Frame.cacheNoun, sureSet]
  generalize hwas : Treap.get c2.rest.sure b = was at hget ⊢
  generalize b.toNoun = bN at *
  generalize FinMap.toNoun NeedOrd.toNoun c2.rest.sure = sureN at *
  unfold memTailF
  cases was with
  | none =>
    have hk : keptSur true keep (Option.none : Option NeedOrd) sur = sur := rfl
    rw [hk]
    simp only [Option.getD_none, ← noneN_eq]
    by_cases hne : sur.toNoun = C (A 1701736302) (A 0)
    · have hmv : (sur.toNoun = C (A 1701736302) (A 0)) = True := eq_true hne
      cases keep <;>
      simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hmv]
    · cases keep <;>
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hne]
  | some w =>
    simp only [Option.getD_some]
    cases keep with
    | false =>
      have hk : keptSur true false (some w) sur = sur := rfl
      rw [hk]
      by_cases hne : sur.toNoun = w.toNoun
      · have hmv : (sur.toNoun = w.toNoun) = True := eq_true hne
        simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hmv]
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hne]
    | true =>
      have hk : keptSur true true (some w) sur = w := rfl
      rw [hk]
      have hputw := hput w
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hputw, hgetm]

/-! ## The branch of a previous entry at `%done` -/

/-- The test of a previous entry (`?~  s-previous`), at an entry: the second branch. -/
theorem memTest_some (x rest nb sb : Noun) :
    nock (C (C (A 0) x) rest) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C nb sb))) =
      nock (C (C (A 0) x) rest) sb := by
  simp [nock_exec, eqCode]

/-- **The branch of a previous entry at `%done`** (Hoon 4275 to 4290): `+msg-need-ord-kept` of the new shape and
the previous one, `chg`, the map with the product of `finish` put at `b`, the cache.  `hf0`: `(finish ~)` where the
pessimized shape is the new one; `hf1`: `(finish `np)` where it is not. -/
theorem memSomeD_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (b : Bell) (cape : Cape) (dat : Noun)
    (hless : b.less = Sock.mk cape dat) (mN : FinMap Bell (Straight TM)) (s : Straight TM) (shape np : NeedOrd)
    (str : Straight TM) (mv : Bool) (surN' wasN resR gen2N nmN D0 lorN freN mb mdN keepN topN cacheN dn kd F sam : Noun)
    {mkA mkF mkS mkC hoA hoF hoS hoC kpN : Noun}
    (hk1 : slot? 22486 outC = some mkA) (hk2 : nock outC mkA = some (C mkF (C mkS mkC)))
    (hk3 : nock (C mkF (C (C shape.toNoun (C s.need.toNoun lorN)) mkC)) mkF = some kpN)
    (hh1 : slot? 6102 outC = some hoA) (hh2 : nock outC hoA = some (C hoF (C hoS hoC)))
    (hh3 : nock (C hoF (C (C kpN freN) hoC)) hoF = some np.toNoun)
    (hf0 : np = shape → nock (C memFinishF (C (A 0)
        (memS3 (flag mv) surN' wasN (memSubjD (C shape.toNoun resR) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN keepN (mapN mN)
          topN cacheN (memCtxN dn kd F sam outC))))) memFinishF = some (Straight.toNoun str))
    (hf1 : np ≠ shape → nock (C memFinishF (C (C (A 0) np.toNoun)
        (memS3 (flag mv) surN' wasN (memSubjD (C shape.toNoun resR) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN keepN (mapN mN)
          topN cacheN (memCtxN dn kd F sam outC))))) memFinishF = some (Straight.toNoun str)) :
    nock (C (C (A 0) (Straight.toNoun s)) (C (C memFinishF (C (A 0)
        (memS3 (flag mv) surN' wasN (memSubjD (C shape.toNoun resR) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN keepN (mapN mN)
          topN cacheN (memCtxN dn kd F sam outC)))))
        (memS3 (flag mv) surN' wasN (memSubjD (C shape.toNoun resR) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN keepN (mapN mN)
          topN cacheN (memCtxN dn kd F sam outC))))) memSomeBr =
      some (C (flag (mv || np != s.need)) (C (mapN (Treap.put mN b str)) cacheN)) := by
  have hb : b.toNoun = C (C cape.toNoun dat) b.fol := by
    unfold Bell.toNoun
    rw [hless]
    rfl
  have hputm : nock (C by.put.battery (C (C b.toNoun (Straight.toNoun str)) (C by.battery
      (C (mapN mN) layer2)))) by.put.battery = some (mapN (Treap.put mN b str)) :=
    nock_of_minkR (putByT_link rpLib Straight.toNoun mN b str (A 0) [])
  rw [memSomeBr_eq, flag_or_bne]
  generalize Straight.toNoun str = strN at *
  obtain ⟨nd, k, bl⟩ := s
  simp only [Straight.toNoun] at hk3 ⊢
  generalize HoonMap.toNoun Blob.toNoun bl = blN
  simp only [hb] at hputm hf0 hf1 ⊢
  generalize mapN (Treap.put mN b str) = outN at *
  generalize mapN mN = mlN at *
  unfold memS3 memSubjD memCtxN at hf0 hf1 ⊢
  unfold memSomeL
  have hft : flag true = A 0 := rfl
  have hff : flag false = A 1 := rfl
  by_cases h2 : np = shape
  · subst h2
    have hf := hf0 rfl
    cases mv
    · simp only [hff] at hf ⊢
      by_cases h1 : np.toNoun = nd.toNoun
      · have h1' : (np.toNoun = nd.toNoun) = True := eq_true h1
        simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          hf, h1']
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          hf, h1]
    · simp only [hft] at hf ⊢
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
        hf]
  · have hf := hf1 h2
    have h2n : ¬ np.toNoun = shape.toNoun := fun e => h2 (NeedOrd.toNoun_inj_iff.1 e)
    cases mv
    · simp only [hff] at hf ⊢
      by_cases h1 : np.toNoun = nd.toNoun
      · have h1' : (np.toNoun = nd.toNoun) = True := eq_true h1
        simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          hf, h1', h2n]
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          hf, h1, h2n]
    · simp only [hft] at hf ⊢
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
        hf, h2n]

/-! ## The gate of the roll of `final` at a bell with an entry -/

/-- **The gate of the roll of `final` on the pill's `member`, at a bell WITH an entry in `map-local`** (Hoon 4143
to 3724 at `%done`, then 3741): where the Nock of each callee returns, the gate returns the map with the straight
put at `b`, and the cache of `+collapse-shape`'s `gen` with `.sur` as it is kept (`keptSur true keep`) put at `b`
into `sure.cache`.  `np` is the product of `+msg-need-ord-kept` on the new shape `nnew` and the need of the
entry.  The straight is that of `+to-straight` on `[%next [[ned.bak ~] ~] ~ o]` where `np = nnew` (`ht3`), and on
the `next` of `+coerce-soft` at `np` otherwise (`hq3`).

Beside the arms of `memDone_run`: `+msg-need-ord-kept` (22486 of `outC`), `+held-out` (6102 of `outC`), `+coerce-soft` (3070 of the door). -/
theorem memDoneP_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (s : Straight TM) (hprev : Treap.get mN b = some s) (cN : Noun) (c2 : CacheX)
    (sur nnew np : NeedOrd) (str : Straight TM) (dn kd F scN lsN jhN crest0 : Noun) (imm : List (Nat × Noun))
    {compA compF compS compC bat s0 pay inlA inlF inlS inlC nmN c1N runA runF runS nexN gen1N colA colF colS nedFN
      snedN slokN lazR oN g1 g2 g3 g4 g5 g6 g7 gR bakA bakF bakS bakC bnedN ntoA ntoF ntoS ntoC sordN
      surA surF surS surC clA clF clS gen3N sdA gen4N aoA aoF aoS gen5N tsA tsF tsS mkA mkF mkS mkC csA csF
      csS hoA hoF hoS hoC kpN heldN helN freN retsN mineN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C cape.toNoun dat) b.fol) (C (A 1) (A 1))) (C by.battery (C heldN layer2))))
      by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C cape.toNoun dat) b.fol) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hc1 : slot? 22494 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C lsN (C jhN (C (mapN mN) (C (A 0) (C (C cape.toNoun dat) b.fol)))))) compC))
      compF = some (C bat (C s0 pay)))
    (hi1 : slot? 1526 outC = some inlA) (hi2 : nock outC inlA = some (C inlF (C inlS inlC)))
    (hi3 : nock (C inlF (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) inlC)) inlF = some (C nmN c1N))
    (hr1 : ∀ x, slot? 12287 (C bat x) = some runA)
    (hr2 : ∀ g, nock (C bat (C g pay)) runA = some (C runF (C runS (C bat (C g pay)))))
    (hr3 : nock (C runF (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
      (C bat (C (memGen0 c1N mineN) pay)))) runF = some (C nexN gen1N))
    (hk1 : ∀ x, slot? 6134 (C bat x) = some colA)
    (hk2 : ∀ g, nock (C bat (C g pay)) colA = some (C colF (C colS (C bat (C g pay)))))
    (hk3 : nock (C colF (C (C nexN (C (C cape.toNoun helN) freN)) (C bat (C gen1N pay)))) colF =
      some (C (C nedFN (C (C (C snedN slokN) lazR) oN))
        (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))))
    (hb1 : slot? 195322 outC = some bakA) (hb2 : nock outC bakA = some (C bakF (C bakS bakC)))
    (hb3 : nock (C bakF (C (C nedFN (C cape.toNoun dat)) bakC)) bakF =
      some (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)))
    (hn1 : slot? 22484 outC = some ntoA) (hn2 : nock outC ntoA = some (C ntoF (C ntoS ntoC)))
    (hn3 : nock (C ntoF (C snedN ntoC)) ntoF = some sordN)
    (hn4 : nock (C ntoF (C bnedN ntoC)) ntoF = some nnew.toNoun)
    (hs1 : slot? 179962 outC = some surA) (hs2 : nock outC surA = some (C surF (C surS surC)))
    (hs3 : nock (C surF (C (C (C sordN slokN) cape.toNoun) surC)) surF = some sur.toNoun)
    (hl1 : ∀ x, slot? 24062 (C bat x) = some clA)
    (hl2' : ∀ g, nock (C bat (C g pay)) clA = some (C clF (C clS (C bat (C g pay)))))
    (hl3 : nock (C clF (C (C nedFN (C oN (C (C (C snedN slokN) lazR) cape.toNoun)))
      (C bat (C (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR)))))))) pay)))) clF = some gen3N)
    (hd1 : ∀ x, slot? 5628 (C bat x) = some sdA)
    (hd3 : nock (C bat (C gen3N pay)) sdA = some gen4N)
    (ha1 : ∀ x, slot? 382459 (C bat x) = some aoA)
    (ha2 : ∀ g, nock (C bat (C g pay)) aoA = some (C aoF (C aoS (C bat (C g pay)))))
    (ha3 : nock (C aoF (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (C bat (C gen4N pay)))) aoF = some gen5N)
    (hm1 : slot? 22486 outC = some mkA) (hm2 : nock outC mkA = some (C mkF (C mkS mkC)))
    (hm3 : nock (C mkF (C (C nnew.toNoun (C s.need.toNoun (C cape.toNoun helN))) mkC)) mkF = some kpN)
    (hh1 : slot? 6102 outC = some hoA) (hh2 : nock outC hoA = some (C hoF (C hoS hoC)))
    (hh3 : nock (C hoF (C (C kpN freN) hoC)) hoF = some np.toNoun)
    (ht1 : ∀ x, slot? 764894 (C bat x) = some tsA)
    (ht2 : ∀ g, nock (C bat (C g pay)) tsA = some (C tsF (C tsS (C bat (C g pay)))))
    (ht3 : np = nnew →
      nock (C tsF (C (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))) (C bat (C gen5N pay)))) tsF =
        some (Straight.toNoun str))
    (hq1 : ∀ x, slot? 3070 (C bat x) = some csA)
    (hq2 : ∀ g, nock (C bat (C g pay)) csA = some (C csF (C csS (C bat (C g pay)))))
    (hq3 : np ≠ nnew → ∃ coN gen6N : Noun,
      nock (C csF (C (C np.toNoun (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))))
        (C bat (C gen5N pay)))) csF = some (C coN gen6N) ∧
      nock (C tsF (C coN (C bat (C gen6N pay)))) tsF = some (Straight.toNoun str)) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))) := by
  have hb : b.toNoun = C (C cape.toNoun dat) b.fol := by
    unfold Bell.toNoun
    rw [hless]
    rfl
  have hgetm : nock (C by.get.battery (C b.toNoun (C by.battery (C (mapN mN) layer2)))) by.get.battery =
      some (C (A 0) (Straight.toNoun s)) := by
    have h := nock_of_minkR (getByT_link rpLib Straight.toNoun mN b (A 0) [])
    rw [hprev] at h
    exact h
  -- the front, the tail up to the test, the branch
  have hP := memPre_run hl2 cape.toNoun dat b.fol (flag keep) (mapN mN) cN dn kd F scN lsN jhN crest0 hls hhg hrs hmn hc1 hc2 hc3 hi1
    hi2 hi3 hr1 hr2 hr3 hk1 hk2 hk3 hb1 hb2 hb3 hn1 hn2 hn3 hn4 hs1 hs2 hs3
  have hT := memTailD_run hl2 b keep c2 sur nnew.toNoun (C (C snedN slokN) lazR) nedFN
    (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)) oN
    (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR)))))))) nmN (C bat (C s0 pay))
    (C (C cape.toNoun helN) freN) memSkel (A 1701736292) (mapN mN) (A 0) dn kd F (C scN (C lsN (C jhN crest0))) _ hgetm
  have hS := memSomeD_run hl2 b cape dat hless mN s nnew np str
    (keptSur true keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none)
    (keptSur true keep (Treap.get c2.rest.sure b) sur).toNoun
    (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b))
    (C (C (C snedN slokN) lazR) (C nedFN (C (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm))
      (C oN sur.toNoun))))
    (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR)))))))) nmN (C bat (C s0 pay))
    (C cape.toNoun helN) freN memSkel (A 1701736292) (flag keep) (A 0)
    (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur))) dn kd F
    (C scN (C lsN (C jhN crest0))) hm1 hm2 hm3 hh1 hh2 hh3
    (fun h => by
      rw [hb]
      exact memFinish_run hl2 memFinishF _ _ _ nnew.toNoun (C (C snedN slokN) lazR) nedFN bnedN oN sur.toNoun _ nmN
        s0 (C (C cape.toNoun helN) freN) memSkel (A 1701736292) (flag keep) (mapN mN) (A 0) _ cape.toNoun dat b.fol dn kd F
        (C scN (C lsN (C jhN crest0))) imm (Straight.toNoun str) hl1 hl2' hl3 hd1 hd3 ha1 ha2 ha3 ht1 ht2 (ht3 h))
    (fun h => by
      obtain ⟨coN, gen6N, e1, e2⟩ := hq3 h
      rw [hb]
      exact memFinishD_soft hl2 memFinishF np.toNoun _ _ _ nnew.toNoun (C (C snedN slokN) lazR) nedFN bnedN oN
        sur.toNoun _ nmN s0 (C (C cape.toNoun helN) freN) memSkel (A 1701736292) (flag keep) (mapN mN) (A 0) _ cape.toNoun dat b.fol dn kd F
        (C scN (C lsN (C jhN crest0))) imm (Straight.toNoun str) hl1 hl2' hl3 hd1 hd3 ha1 ha2 ha3 hq1 hq2 e1 ht1 ht2
        e2)
  rw [hb] at hT hS
  unfold finG
  rw [csiMemBody_skel, hb]
  simp only []
  rw [hP, hT, memTest_some, hS]
  simp [slot?, axisPath, axisPathFuel, slotAtPath]

end Formalization.Link
