import lemmas.Compiler.CompSccLoopStep
import lemmas.Compiler.CompSccLoopFin

/-! # The loop of `+compile-scc-in` in the pill: the induction on the fuel (README Gaps 21.11)

* `csf_rec`: the print and the `%=  sweep-loop` (`csfRec`) is the trap on the core with
  `counter` incremented, `st` the sweep's with `any` cleared, `map-local` and `cache` the
  sweep's (`PrintId`: the print gate gives back its sample).
* `trap_loop`: wherever the model's `loop c top n st` returns `s` (from `any` false), the trap
  of the sweeps on the nouns of `st` returns `final c true s`: `[ML' cache']` with `R` of the
  final pass, `nary` of the last member run's cache united with `ML'`.
* `csf_fix_loop`: `csiFix` (the DFS, the `%may` sweep, `top`, the trap) against `compileSccIn c
  false`, with the DFS and `top` as hypotheses on their products.
* `csi_gate_loop`: the gate `+compile-scc-in` on a cache miss with `done` false. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {N : Type} [DecidableEq N]

/-! ## `csfRec` -/

/-- **The print and the `%=  sweep-loop`**: on `[res core]` with `res = [[ANY TK RN CG] ML' CA']`,
`csfRec` is the trap on the core with `counter` `k + 1`, `st` `[| TK RN CG]`, `map-local` `ML'`
and `cache` `CA'`. -/
theorem csf_rec (p : LoopP) (hpr : PrintId p) (k : Nat) (ST ML CA ANY TK RN CG ML' CA' : Noun) :
    nock (C (C (C ANY (C TK (C RN CG))) (C ML' CA')) (p.core (A k) ST ML CA)) csfRec
      = nock (p.core (A (k + 1)) (C (A 1) (C TK (C RN CG))) ML' CA') csfTrap := by
  obtain ⟨BAT, SAM, CTX, hp, hid⟩ := hpr k ST ML CA (C (C ANY (C TK (C RN CG))) (C ML' CA'))
  have hrec : ∀ X, nock X csfRec = nock X (C (A 8) (C csfRecPrint (C (A 9) (C (A 2) (C (A 10)
      (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) csfRecCall))) (C (A 0) (A 2)))))))) := by
    intro X; rw [csfRec_eq]
  rw [hrec]
  have hcall : nock (C (C (C ANY (C TK (C RN CG))) (C ML' CA')) (p.core (A k) ST ML CA)) csfRecCall
      = nock (p.core (A (k + 1)) (C (A 1) (C TK (C RN CG))) ML' CA') csfTrap := by
    unfold csfRecCall LoopP.core csfCore LoopP.subj csiSam
    simp [nock_exec]
  cases e : nock (p.core (A (k + 1)) (C (A 1) (C TK (C RN CG))) ML' CA') csfTrap with
  | none =>
    rw [e] at hcall
    simp [nock_exec, hp, hcall]
  | some x =>
    rw [e] at hcall
    simp [nock_exec, hp, hcall, hid]

/-- `csfFin` on `[res core]` is `final` on `[& map-local cache]` of the core. -/
theorem csf_fin (p : LoopP) (CNT ST ML CA RES : Noun) :
    nock (C RES (p.core CNT ST ML CA)) csfFin
      = nock (C fBody (C (C (A 0) (C ML CA)) p.sm)) fBody := by
  unfold csfFin LoopP.core csfCore LoopP.subj LoopP.fg
  simp [nock_exec]

/-! ## The model side -/

/-- `member` reads only `ml` and `sure` of the state for its new `ml` and `sure`. -/
theorem member_congr (c : Cfg Noun N) (top : Noun → N) (b : Noun) (m : Mode) (keep : Bool)
    (s t : St Noun N) (h1 : s.ml = t.ml) (h2 : s.sure = t.sure) :
    (member c top b m keep s).2.ml = (member c top b m keep t).2.ml ∧
      (member c top b m keep s).2.sure = (member c top b m keep t).2.sure := by
  obtain ⟨ml, sure, _, _, _, _, _, _, _, _⟩ := s
  obtain ⟨ml', sure', _, _, _, _, _, _, _, _⟩ := t
  simp only at h1 h2
  subst h1 h2
  exact ⟨rfl, rfl⟩

/-- So does the final pass. -/
theorem final_congr (c : Cfg Noun N) (keep : Bool) (s t : St Noun N) (h1 : s.ml = t.ml)
    (h2 : s.sure = t.sure) :
    (final c keep s).ml = (final c keep t).ml ∧ (final c keep s).sure = (final c keep t).sure := by
  unfold final
  generalize c.scc = l
  induction l generalizing s t with
  | nil => exact ⟨h1, h2⟩
  | cons b l ih =>
    simp only [List.foldl_cons]
    obtain ⟨e1, e2⟩ := member_congr c (fun _ => c.none) b Mode.done keep s t h1 h2
    exact ih _ _ e1 e2

/-! ## The induction -/

/-- **The trap of the sweeps against `loop`**: from a state with `any` false whose nouns are
`ST` (`StN`), `ML`, `CA` (`R`), wherever `loop c top n st` returns `s`, the trap on the core
returns `[ML' [NARYU REST]]`, where `R` relates `final c true s` to `ML'` and the cache
`[NARY REST]` of the last member run of the final pass, and `NARYU` is `(~(uni by NARY) ML')`.
Track K56: the `%must` gate is asked at the states of a predicate `Du` only (at every `keep`: the
sweep's `keep` is `!free`), and `Du` has to hold after any prefix of `order` in every sweep the
loop starts from `st` on (`SweepFrom`). -/
theorem trap_loop (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (p : LoopP) (top : Noun → N)
    {Du : St Noun N → Prop} (hmust : ∀ keep, MemGateAt Du c R p.ctx top p.TOP Mode.must (A 0x7473756d) keep)
    {D : St Noun N → Prop}
    (hdone : MemGateAt D c R p.ctx (fun _ => c.none) (A 0) Mode.done (A 0x656e6f64) true)
    (hkids : KidsN c p.KIDS) (hscc : SccN c p.SCC) (hrd : MlRead R)
    (hord : p.ORD = listN c.order) (hsub : ∀ b ∈ c.order, b ∈ c.scc) (hpr : PrintId p)
    (J : DoneInv c R p.ctx D := DoneInv.triv c R p.ctx D) :
    ∀ (n : Nat) (st s : St Noun N) (k : Nat) (ST ML CA : Noun), st.any = false →
      loop c top n st = some s →
      (∀ pre post, c.scc = pre ++ post → D (pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) s)) →
      (∀ st', SweepFrom c top st st' → ∀ pre post, c.order = pre ++ post → Du (pre.foldl (sweepStep c top) st')) →
      StN st ST → R st.ml st.sure ML CA →
      ∃ ML' CA', R (final c true s).ml (final c true s).sure ML' CA' ∧
        (∀ NARY REST NARYU, CA' = C NARY REST →
          nock (C by.uni.battery (C ML' (C by.battery (C NARY layer2)))) by.uni.battery = some NARYU →
          nock (p.core (A k) ST ML CA) csfTrap = some (C ML' (C NARYU REST))) ∧
        J.I s c.scc.reverse (final c true s) ML' := by
  intro n
  induction n with
  | zero => intro st s k ST ML CA _ h; simp [loop] at h
  | succ n ih =>
    intro st s k ST ML CA h0 hl hD hDu hst hR
    obtain ⟨ST1, ML1, CA1, hsw, hst1, hR1⟩ :=
      sw_roll c R p top hmust hkids hrd hord hsub (A k) st ST ML CA hst hR (hDu st (SweepFrom.here st))
    obtain ⟨RAN, CHG, rfl, hran, hchg⟩ := hst1
    simp only [loop] at hl
    cases ha : (sweep c top st).any with
    | true =>
      simp only [ha, if_true] at hl
      have htr := csf_trap_rec (A k) ST (C p.TOP (C p.MAY (C p.ORD (p.subj ML CA))))
        (A (sweep c top st).tick) (A (sweep c top st).ned) (C RAN CHG) (C ML1 CA1)
        (by rw [ha] at hsw; exact hsw)
      obtain ⟨ML', CA', hR', hgo, hJ⟩ := ih _ s (k + 1)
        (C (A 1) (C (A (sweep c top st).tick) (C (A (sweep c top st).ned) (C RAN CHG))))
        ML1 CA1 rfl hl hD (fun st' h => hDu st' (SweepFrom.next ha (by simp [nextSt, ha]) h))
        ⟨RAN, CHG, rfl, hran, hchg⟩ hR1
      refine ⟨ML', CA', hR', fun NARY REST NARYU hc hu => ?_, hJ⟩
      have e1 : nock (p.core (A k) ST ML CA) csfTrap
          = nock (C (C (C (A 0) (C (A (sweep c top st).tick) (C (A (sweep c top st).ned) (C RAN CHG))))
              (C ML1 CA1)) (p.core (A k) ST ML CA)) csfRec := htr
      rw [e1, csf_rec p hpr k ST ML CA (A 0) _ (A (sweep c top st).ned) (C RAN CHG) ML1 CA1]
      exact hgo NARY REST NARYU hc hu
    | false =>
      simp only [ha] at hl
      cases hl
      obtain ⟨hsame, _⟩ := foldl_noany c top c.order st h0 ha
      have hsw' : sweep c top st = st := hsame
      have hRs : R ({ sweep c top st with any := false, sw := (sweep c top st).sw ++ [false] } : St Noun N).ml
          ({ sweep c top st with any := false, sw := (sweep c top st).sw ++ [false] } : St Noun N).sure ML CA := by
        show R (sweep c top st).ml (sweep c top st).sure ML CA
        rw [hsw']; exact hR
      obtain ⟨ML', CA', hR', hfin, hJ⟩ := fin_scc_gate c R p true hdone hscc _ ML CA hRs hD (J.I _) (J.step _) []
        (J.nil _ ML)
      refine ⟨ML', CA', hR', fun NARY REST NARYU hc hu => ?_, by simpa using hJ⟩
      · have htr := csf_trap_end (A k) ST (C p.TOP (C p.MAY (C p.ORD (p.subj ML CA))))
          (A (sweep c top st).tick) (A (sweep c top st).ned) (C RAN CHG) (C ML1 CA1)
          (by rw [ha] at hsw; exact hsw)
        have e3 : nock (p.core (A k) ST ML CA) csfTrap
            = nock (C (C (C (A 1) (C (A (sweep c top st).tick) (C (A (sweep c top st).ned) (C RAN CHG))))
                (C ML1 CA1)) (p.core (A k) ST ML CA)) csfFin := htr
        rw [e3, csf_fin]
        exact hfin NARY REST NARYU hc hu

/-! ## `csiFix` against `compileSccIn c false` -/

/-- **`csiFix` against the model**: the DFS gives `order` (`hdfs`, a hypothesis on its product),
the `%may` `+roll` gives `[MAY CA1]` (`may_roll`), the `=^` puts `CA1` at `cache`, `top` gives
`TOP` and the member gate on `%must` with that `TOP` meets `MemGate` for `topOf` of the `%may`
state (`hmust`, one hypothesis for both), then the trap runs (`trap_loop`).  Wherever
`compileSccIn c false fuel st0` returns `s`, `csiFix` returns `[ML' [NARYU REST]]` with `R s`
of `ML'` and the last member run's cache `[NARY REST]`, `NARYU = (~(uni by NARY) ML')`. -/
theorem csf_fix_loop (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (p : LoopP) (hR0 : ∀ ml sure ML CA, R ml sure ML CA → R (fun _ => none) sure (A 0) CA)
    {Dm Du : St Noun N → Prop}
    (hmay : MemGateAt Dm c R p.ctx (fun _ => c.none) (A 0) Mode.may (A 0x79616d) false)
    {D : St Noun N → Prop}
    (hdone : MemGateAt D c R p.ctx (fun _ => c.none) (A 0) Mode.done (A 0x656e6f64) true)
    (st0 : St Noun N)
    (hmust : ∀ MAY CA1, R (maySweep c st0).ml (maySweep c st0).sure MAY CA1 →
      ∃ TOP, nock (C MAY (C p.ORD (p.subj (A 0) CA1))) csfTop = some TOP ∧
        ∀ keep, MemGateAt Du c R p.ctx (topOf c (maySweep c st0)) TOP Mode.must (A 0x7473756d) keep)
    (hkids : KidsN c p.KIDS) (hscc : SccN c p.SCC) (hrd : MlRead R)
    (hord : p.ORD = listN c.order) (hsub : ∀ b ∈ c.order, b ∈ c.scc)
    (hdfs : nock (p.subj (A 0) p.CA0) csfOrder = some p.ORD)
    (hpr : ∀ TOP MAY, PrintId { p with TOP := TOP, MAY := MAY })
    (hR : R st0.ml st0.sure (A 0) p.CA0) (fuel : Nat) (s : St Noun N)
    (hs : compileSccIn c false fuel st0 = some s) (J : DoneInv c R p.ctx D := DoneInv.triv c R p.ctx D)
    (hD : ∀ sw, sweepsOf c fuel st0 = some sw → ∀ pre post, c.scc = pre ++ post → D (pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) sw) := by
      intros; trivial)
    (hDm : ∀ s, MaySt c st0 s → Dm s := by intros; trivial)
    (hDu : ∀ s, MustSt c st0 s → Du s := by intros; trivial) :
    ∃ ML' CA', R s.ml s.sure ML' CA' ∧ (∀ NARY REST NARYU, CA' = C NARY REST →
      nock (C by.uni.battery (C ML' (C by.battery (C NARY layer2)))) by.uni.battery = some NARYU →
      nock (p.subj (A 0) p.CA0) csiFix = some (C ML' (C NARYU REST))) ∧
      ∃ sw, sweepsOf c fuel st0 = some sw ∧ J.I sw c.scc.reverse s ML' := by
  obtain ⟨MAY, CA1, hm1, hR1⟩ := may_roll c R p hmay hord hsub st0 p.CA0 hR hDm
  obtain ⟨TOP, htop, hmust'⟩ := hmust MAY CA1 hR1
  have hput : nock (C (C MAY CA1) (C p.ORD (p.subj (A 0) p.CA0))) csfPut
      = some (C (C MAY CA1) (C p.ORD (p.subj (A 0) CA1))) := by
    unfold csfPut LoopP.subj csiSam; simp [nock_exec]
  have hcons : nock (C (C MAY CA1) (C p.ORD (p.subj (A 0) CA1))) csfCons
      = some (C MAY (C p.ORD (p.subj (A 0) CA1))) := by
    unfold csfCons; simp [nock_exec]
  have hfix := csf_fix _ _ _ _ _ _ hdfs hm1 hput hcons htop
  unfold compileSccIn at hs
  simp only [Bool.false_eq_true, if_false, Option.map_eq_some_iff] at hs
  obtain ⟨s', hl, rfl⟩ := hs
  obtain ⟨ML', CA', hR', hgo, hJ⟩ := trap_loop c R { p with TOP := TOP, MAY := MAY }
    (topOf c (maySweep c st0)) hmust' hdone hkids hscc hrd hord hsub (hpr TOP MAY) J fuel _ s' 0 csfSt0
    (A 0) CA1 rfl hl (hD s' hl) (fun st' h pre post e => hDu _ ⟨st', h, pre, post, e, rfl⟩)
    (stN_st0 _ rfl rfl rfl rfl rfl) (hR0 _ _ _ _ hR1)
  exact ⟨ML', CA', hR', fun NARY REST NARYU hc hu => by rw [hfix]; exact hgo NARY REST NARYU hc hu, s', hl, hJ⟩

/-! ## The gate `+compile-scc-in` -/

/-- **The gate on a cache miss with `done` false** is `csiFix` on its subject: the cache test
gives `|` (`hlevy`), `kids` is `KIDS` (`hkids`), `done` is `|` (`hdn`); then `member` and `final`
are pushed. -/
theorem csi_to_fix (SCC LONG JH CA0 KIDS : Noun) (TOP MAY ORD : Noun)
    (hlevy : nock (C csiBody (C (csiSam SCC LONG JH CA0) compK)) csiLevy = some (A 1))
    (hkids : nock (C (A 0) (C csiBody (C (csiSam SCC LONG JH CA0) compK))) csiKids = some KIDS)
    (hdn : nock (C KIDS (C (A 0) (C csiBody (C (csiSam SCC LONG JH CA0) compK)))) csiDone
      = some (A 1)) :
    nock (C csiBody (C (csiSam SCC LONG JH CA0) compK)) csiBody
      = nock ((⟨A 1, KIDS, SCC, LONG, JH, CA0, TOP, MAY, ORD⟩ : LoopP).subj (A 0) CA0) csiFix := by
  have hma : ∀ d, nock d memArm = some (C memBody (C memBunt d)) := by
    intro d; unfold memArm memHint; generalize memBody = B; generalize memBunt = U; simp [nock_exec]
  conv => { lhs; arg 2; unfold csiBody }
  unfold LoopP.subj LoopP.fg LoopP.sm LoopP.mg LoopP.ctx csiSM csiCtx memCtx
  simp [nock_exec, hlevy, hkids, hdn, hma, csiFinalA]
  rfl

/-- **`csi_gate_loop`: the gate `+compile-scc-in` on `[scc long-ska jets-hot cache]` as a loop.**
On a cache miss (`hlevy`) with `done` false (`hdn`), wherever the model `compileSccIn c false
fuel st0` returns `s`, the gate returns `[M [NARYU REST]]`: `R` relates `s` (the state after
`final c true`) to `M` and the cache `[NARY REST]` of the last member run, and `NARYU` is
`(~(uni by NARY) M)`.  The hypotheses about `+run` are the member gate on `%may`, `%must` and
`%done` (`MemGate`); the others are on products of pushes not linked here (the cache test,
`kids`, `done`, the DFS `hdfs`, `top` inside `hmust`), the print (`PrintId`), and `MlRead R`: the
sweep reads the need of a member's entry of `map-local` before and after its compile (`nee`).
Track K55: the `%done` gate is asked at `keep` `&` and at the states of a predicate `D` only
(`MemGateAt`), and `hD` says that `D` holds at every state of the model's final pass (after any
prefix of the SCC, from the state `sw` the sweeps left); `D := fun _ => True` is the old statement
(`MemGate.at`, `hD` by its default).  Track K56: the same for the sweeps: the `%may` gate at `keep` `|`
and at the states of `Dm`, the `%must` gate at the states of `Du` (every `keep`); `hDm`, `hDu`: they
hold at the states of the sweeps (`MaySt`, `MustSt`: after any prefix of `order`, from `st0` in the
`%may` sweep, from every state the loop starts a sweep at in the `%must` sweeps). -/
theorem csi_gate_loop (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (SCC LONG JH CA0 KIDS ORD : Noun)
    (hlevy : nock (C csiBody (C (csiSam SCC LONG JH CA0) compK)) csiLevy = some (A 1))
    (hkidsP : nock (C (A 0) (C csiBody (C (csiSam SCC LONG JH CA0) compK))) csiKids = some KIDS)
    (hdn : nock (C KIDS (C (A 0) (C csiBody (C (csiSam SCC LONG JH CA0) compK)))) csiDone
      = some (A 1))
    (p : LoopP) (hp : p = ⟨A 1, KIDS, SCC, LONG, JH, CA0, A 0, A 0, ORD⟩)
    (hR0 : ∀ ml sure ML CA, R ml sure ML CA → R (fun _ => none) sure (A 0) CA)
    {Dm Du : St Noun N → Prop}
    (hmay : MemGateAt Dm c R p.ctx (fun _ => c.none) (A 0) Mode.may (A 0x79616d) false)
    {D : St Noun N → Prop}
    (hdone : MemGateAt D c R p.ctx (fun _ => c.none) (A 0) Mode.done (A 0x656e6f64) true)
    (st0 : St Noun N)
    (hmust : ∀ MAY CA1, R (maySweep c st0).ml (maySweep c st0).sure MAY CA1 →
      ∃ TOP, nock (C MAY (C ORD (p.subj (A 0) CA1))) csfTop = some TOP ∧
        ∀ keep, MemGateAt Du c R p.ctx (topOf c (maySweep c st0)) TOP Mode.must (A 0x7473756d) keep)
    (hkids : KidsN c KIDS) (hscc : SccN c SCC) (hrd : MlRead R)
    (hord : ORD = listN c.order) (hsub : ∀ b ∈ c.order, b ∈ c.scc)
    (hdfs : nock (p.subj (A 0) CA0) csfOrder = some ORD)
    (hpr : ∀ TOP MAY, PrintId { p with TOP := TOP, MAY := MAY })
    (hR : R st0.ml st0.sure (A 0) CA0) (fuel : Nat) (s : St Noun N)
    (hs : compileSccIn c false fuel st0 = some s) (J : DoneInv c R p.ctx D := DoneInv.triv c R p.ctx D)
    (hD : ∀ sw, sweepsOf c fuel st0 = some sw → ∀ pre post, c.scc = pre ++ post → D (pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) sw) := by
      intros; trivial)
    (hDm : ∀ s, MaySt c st0 s → Dm s := by intros; trivial)
    (hDu : ∀ s, MustSt c st0 s → Du s := by intros; trivial) :
    ∃ M CA', R s.ml s.sure M CA' ∧ (∀ NARY REST NARYU, CA' = C NARY REST →
      nock (C by.uni.battery (C M (C by.battery (C NARY layer2)))) by.uni.battery = some NARYU →
      nock (C csiBody (C (csiSam SCC LONG JH CA0) compK)) csiBody = some (C M (C NARYU REST))) ∧
      ∃ sw, sweepsOf c fuel st0 = some sw ∧ J.I sw c.scc.reverse s M := by
  subst hp
  obtain ⟨M, CA', hR', hgo, hJ⟩ := csf_fix_loop c R _ hR0 hmay hdone st0 hmust hkids hscc hrd hord hsub hdfs
    hpr hR fuel s hs J hD hDm hDu
  exact ⟨M, CA', hR', fun NARY REST NARYU hc hu => by
    rw [csi_to_fix SCC LONG JH CA0 KIDS (A 0) (A 0) ORD hlevy hkidsP hdn]; exact hgo NARY REST NARYU hc hu, hJ⟩

end Compiler
end Formalization
