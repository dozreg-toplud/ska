import lemmas.Fin.FinDetDrv
import lemmas.Total.DrvFinal
import lemmas.RunS.RunClose
import lemmas.RunS.RunMeanDefer

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `ClsSide` at the compiles of the driver (track FIN, runs seventeen and eighteen, 2026-12-22)

`fin_of_cls` (`FinAdapt.lean`) takes `Cls env snd code false sf none nm` of the inlined nomm of the member, and
`Cls.of_side` (`lemmas/RunS/RunClose.lean`) gives it from `ClsSide env snd code nm`: the callee of every direct
call without a cell key has a need, and every `%mean` without a constant has a need of its bell and, where its trap
is not sound, a bell sock that is normal and not `%void`.

Here `ClsSide` is derived, with no premise left:

* `clsSide_of_called`: from (a) the totality track's `Called` (every callee whose need is asked has one), (b) "a
  bell with a need has a sock" (this track's `stOK_need`), (c) the socks of the bells of the `%mean` nodes are
  normal;
* `clsSide_of_run`, `cls_of_run`: at every `done` event of a run of the driver, in the environment that
  `naryOK_of_run_pure_start` reads (the environment of the event with the need of the member overridden by the
  need of the table behind the run).  (a) is the totality track's `finalStatics` at the statics of the event
  (`compileAll_drv`), (b) is `stOK_need` at the invariant of the event (`compileAll_ok`), (c) is (CAPE-NORM) of
  the bells of the code table: the bell of a `%mean` of the inlined nomm is one (the totality track's `Members`).

Until run eighteen (c) was (TRAP-CELL) per node as a hypothesis (`MeanTrap`), in a form that could not hold; it
is a theorem of `lemmas/RunS/RunTrapFit.lean` now (`trap_cell`, from the clause of `Annot` at `%mean`), read
inside the law of the deferred `%mean`. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **`ClsSide` from (CALLED)**: `Called` in an environment `env`, read in an environment `env'` that has a need
wherever `env` has one, the same constants of `%mean`, and a sock at every bell with a need; with normal socks at
the bells of the callees (`Total.callB`: direct calls and `%mean`s). -/
theorem clsSide_of_called {env env' : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hneed : ∀ a n, env.need a = some n → ∃ n', env'.need a = some n')
    (hmk : ∀ b, Comp.meanKonst env' b = Comp.meanKonst env b)
    (hv : ∀ a n, env'.need a = some n → a.less ≠ Sock.void) :
    ∀ nm : Nomm, Total.Called env nm → (∀ b, b ∈ Total.callB nm → sockNorm b.less = true) →
      ClsSide env' snd code nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | n0 a => intro _ _; trivial
  | n1 x => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro hc ht
    obtain ⟨hi, hp, hq⟩ := hc
    refine ⟨ihp hp (fun b hb => ht b (by rcases info with _ | ⟨b', key'⟩ <;> simp [Total.callB, hb])),
      ihq hq (fun b hb => ht b (by rcases info with _ | ⟨b', key'⟩ <;> simp [Total.callB, hb])), ?_⟩
    intro b key e
    obtain ⟨n, hn, -⟩ := hi b key e
    cases key with
    | none => exact Or.inr (hneed b n hn)
    | some kk =>
      cases kk with
      | atom a => exact Or.inr (hneed b n hn)
      | cell kh kt => exact Or.inl ⟨kh, kt, rfl⟩
  | n3 p ih => intro hc ht; exact ih hc (fun b hb => ht b (by simp [Total.callB, hb]))
  | n4 p ih => intro hc ht; exact ih hc (fun b hb => ht b (by simp [Total.callB, hb]))
  | n5 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | n6 p q r ihp ihq ihr =>
    intro hc ht
    exact ⟨ihp hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihr hc.2.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | n7 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | n10 a v q ihv ihq =>
    intro hc ht
    exact ⟨ihv hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | n11s tag q body ih => intro hc ht; exact ih hc (fun b hb => ht b (by simp [Total.callB, hb]))
  | n11d tag hh q body ihh ihq =>
    intro hc ht
    exact ⟨ihh hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | n12 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 (fun b hb => ht b (by simp [Total.callB, hb])), ihq hc.2 (fun b hb => ht b (by simp [Total.callB, hb]))⟩
  | mean p b q body k ihp ihq =>
    intro hc ht
    obtain ⟨hm, hp, hq⟩ := hc
    refine ⟨ihp hp (fun b hb => ht b (by simp [Total.callB, hb])), ihq hq (fun b hb => ht b (by simp [Total.callB, hb])), ?_⟩
    intro hk
    have hk' : Comp.meanKonst env b = none := by rw [← hmk]; exact hk
    obtain ⟨n, hn, -⟩ := hm hk'
    obtain ⟨n', hn'⟩ := hneed b n hn
    exact ⟨n', hn', fun _ => ⟨ht b (by simp [Total.callB]), hv b n' hn'⟩⟩

/-- **`ClsSide` of the inlined nomm of the member at a `done` event of a run of the driver**, in the environment
of the event with the need of the member overridden by the need of the table behind the run.  No premise left
but the statics of the table and of the run; `hn` is (CAPE-NORM) of the bells of the code table. -/
theorem clsSide_of_run {T : Tab} (hT : HotOK T) (htb : Total.TabOK T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0) (hc0 : CacheOK c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {nm : Nomm} (hinl : T.inl e.b = some nm) {nd : NeedOrd} (hnd : tabNeed c e.b = some nd) :
    ClsSide (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code nm := by
  obtain ⟨-, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
  obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1⟩ :=
    compileAll_drv htb l _ _ c log hmem hls (fun _ h => by cases h) h e he hk
  have hst : StOK e.scc e.ml e.top e.c := hlok e he
  obtain ⟨nm', cape, dat, hinl', hless, -, hcal, -⟩ := Total.finalStatics htb hmb hoo hbo e.ml e.c hmln hc1
  rw [hinl] at hinl'
  cases hinl'
  have hnorm : ∀ b, b ∈ Total.callB nm → sockNorm b.less = true := by
    obtain ⟨-, nm2, hinl2, -, hcb⟩ := hmb e.b hbo
    rw [hinl] at hinl2
    cases hinl2
    intro b hb
    obtain ⟨m', hm'⟩ := hcb b hb
    exact hn b m' hm'
  refine clsSide_of_called (env := envOf T e.scc e.ml [] e.c) ?_ ?_ ?_ nm hcal hnorm
  · intro a n hn
    by_cases hab : a = e.b
    · exact ⟨nd, by rw [ovr_need, if_pos hab, hnd]⟩
    · refine ⟨n, ?_⟩
      rw [ovr_need, if_neg hab]
      show needOf T e.scc e.ml e.top e.c a = some n
      rw [htop]
      exact hn
  · intro b
    unfold Ev.env
    rw [htop]
    rfl
  · intro a n hn
    by_cases hab : a = e.b
    · rw [hab, hless]
      exact Sock.noConfusion
    · rw [ovr_need, if_neg hab] at hn
      exact (stOK_need hT hst a n hn).2

/-- **`Cls` of the inlined nomm of the member at a `done` event of a run of the driver**: the premise `hcl` of
`naryOK_of_run_pure_start` (`FinShapeStart.lean`), with no premise about traps. -/
theorem cls_of_run {T : Tab} (hT : HotOK T) (htb : Total.TabOK T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0) (hc0 : CacheOK c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {nm : Nomm} (hinl : T.inl e.b = some nm) {nd : NeedOrd} (hnd : tabNeed c e.b = some nd) :
    ∃ sf, Cls (gul := gul) (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code false sf none nm :=
  ⟨true, Cls.of_side nm (clsSide_of_run hT htb hn hmem hls hc0 h he hk hinl hnd) none⟩

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms clsSide_of_called
#print axioms clsSide_of_run
#print axioms cls_of_run
end Axioms
