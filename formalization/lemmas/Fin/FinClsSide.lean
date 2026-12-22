import lemmas.Fin.FinDetDrv
import lemmas.Total.DrvFinal
import lemmas.RunS.RunClose
import lemmas.RunS.RunMeanDefer

/-! # `ClsSide` at the compiles of the driver (track FIN, run seventeen, 2026-12-22)

`fin_of_cls` (`FinAdapt.lean`) takes `Cls env snd code false sf none nm` of the inlined nomm of the member, and
`Cls.of_side` (`lemmas/RunS/RunClose.lean`) gives it from `ClsSide env snd code nm`: the callee of every direct
call without a cell key has a need, and every `%mean` without a constant has a need of its bell and, where its trap
is not sound, (TRAP-CELL) and a bell sock that is not `%void`.

Here `ClsSide` is derived:

* `clsSide_of_called`: from (a) the totality track's `Called` (every callee whose need is asked has one), (b) "a
  bell with a need has a sock" (this track's `stOK_need`), (c) (TRAP-CELL) at every deferred `%mean` whose trap is
  not sound, as ONE hypothesis in the shape of the nomm (`MeanTrap`);
* `clsSide_of_run`, `cls_of_run`: at every `done` event of a run of the driver, in the environment that
  `naryOK_of_run_pure_start` reads (the environment of the event with the need of the member overridden by the
  need of the table behind the run).  (a) is the totality track's `finalStatics` at the statics of the event
  (`compileAll_drv`), (b) is `stOK_need` at the invariant of the event (`compileAll_ok`).  Left: `MeanTrap`.

RUN EIGHTEEN: `MeanTrap` cannot be discharged, because `TrapCell` as stated is false in general (it asks every
subject that fits the trap nomm alone; `trapCell_false`, `FinTrapCell.lean`).  `Annot.mean` has since run eighteen
the clause that ties the trap to the bell, and (TRAP-CELL) at the subjects that fit the `%mean` node is a theorem
(`trapCellAt`); `clsSideAt_of_run` (`FinTrapCell.lean`) is this file's `clsSide_of_run` with that form and no
premise about traps. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **(TRAP-CELL) at every deferred `%mean` of the nomm whose trap is not sound**: the hypothesis (c) of
`ClsSide`, in the shape of the nomm. -/
def MeanTrap (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) : Nomm → Prop
  | Nomm.cons p q => MeanTrap env snd code p ∧ MeanTrap env snd code q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q _ => MeanTrap env snd code p ∧ MeanTrap env snd code q
  | Nomm.n3 p => MeanTrap env snd code p
  | Nomm.n4 p => MeanTrap env snd code p
  | Nomm.n5 p q => MeanTrap env snd code p ∧ MeanTrap env snd code q
  | Nomm.n6 p q r => MeanTrap env snd code p ∧ MeanTrap env snd code q ∧ MeanTrap env snd code r
  | Nomm.n7 p q => MeanTrap env snd code p ∧ MeanTrap env snd code q
  | Nomm.n10 _ v q => MeanTrap env snd code v ∧ MeanTrap env snd code q
  | Nomm.n11s _ q _ => MeanTrap env snd code q
  | Nomm.n11d _ h q _ => MeanTrap env snd code h ∧ MeanTrap env snd code q
  | Nomm.n12 p q => MeanTrap env snd code p ∧ MeanTrap env snd code q
  | Nomm.mean p b q _ k => MeanTrap env snd code p ∧ MeanTrap env snd code q ∧
      (Comp.meanKonst env b k = none → ∀ n, env.need b = some n → snd p n = false → TrapCell code p b)

/-- **`ClsSide` from (CALLED)**: `Called` in an environment `env`, read in an environment `env'` that has a need
wherever `env` has one, the same constants of `%mean`, and a sock at every bell with a need; with (TRAP-CELL) at
the deferred `%mean` nodes whose trap is not sound. -/
theorem clsSide_of_called {env env' : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (hneed : ∀ a n, env.need a = some n → ∃ n', env'.need a = some n')
    (hmk : ∀ b k, Comp.meanKonst env' b k = Comp.meanKonst env b k)
    (hv : ∀ a n, env'.need a = some n → a.less ≠ Sock.void) :
    ∀ nm : Nomm, Total.Called env nm → MeanTrap env' snd code nm → ClsSide env' snd code nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | n0 a => intro _ _; trivial
  | n1 x => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro hc ht
    obtain ⟨hi, hp, hq⟩ := hc
    refine ⟨ihp hp ht.1, ihq hq ht.2, ?_⟩
    intro b key e
    obtain ⟨n, hn, -⟩ := hi b key e
    cases key with
    | none => exact Or.inr (hneed b n hn)
    | some kk =>
      cases kk with
      | atom a => exact Or.inr (hneed b n hn)
      | cell kh kt => exact Or.inl ⟨kh, kt, rfl⟩
  | n3 p ih => intro hc ht; exact ih hc ht
  | n4 p ih => intro hc ht; exact ih hc ht
  | n5 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | n6 p q r ihp ihq ihr =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2.1 ht.2.1, ihr hc.2.2 ht.2.2⟩
  | n7 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | n10 a v q ihv ihq =>
    intro hc ht
    exact ⟨ihv hc.1 ht.1, ihq hc.2 ht.2⟩
  | n11s tag q body ih => intro hc ht; exact ih hc ht
  | n11d tag hh q body ihh ihq =>
    intro hc ht
    exact ⟨ihh hc.1 ht.1, ihq hc.2 ht.2⟩
  | n12 p q ihp ihq =>
    intro hc ht
    exact ⟨ihp hc.1 ht.1, ihq hc.2 ht.2⟩
  | mean p b q body k ihp ihq =>
    intro hc ht
    obtain ⟨hm, hp, hq⟩ := hc
    obtain ⟨tp, tq, tt⟩ := ht
    refine ⟨ihp hp tp, ihq hq tq, ?_⟩
    intro hk
    have hk' : Comp.meanKonst env b k = none := by rw [← hmk]; exact hk
    obtain ⟨n, hn, -⟩ := hm hk'
    obtain ⟨n', hn'⟩ := hneed b n hn
    exact ⟨n', hn', fun hs => ⟨tt hk n' hn' hs, hv b n' hn'⟩⟩

/-- **`ClsSide` of the inlined nomm of the member at a `done` event of a run of the driver**, in the environment
of the event with the need of the member overridden by the need of the table behind the run.  Left: (TRAP-CELL) at
the deferred `%mean` nodes (`MeanTrap`). -/
theorem clsSide_of_run {T : Tab} (hT : HotOK T) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0) (hc0 : CacheOK c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {nm : Nomm} (hinl : T.inl e.b = some nm) {nd : NeedOrd} (hnd : tabNeed c e.b = some nd)
    (htrap : MeanTrap (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code nm) :
    ClsSide (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code nm := by
  obtain ⟨-, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
  obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1⟩ :=
    compileAll_drv htb l _ _ c log hmem hls (fun _ h => by cases h) h e he hk
  have hst : StOK e.scc e.ml e.top e.c := hlok e he
  obtain ⟨nm', cape, dat, hinl', hless, -, hcal, -⟩ := Total.finalStatics htb hmb hoo hbo e.ml e.c hmln hc1
  rw [hinl] at hinl'
  cases hinl'
  refine clsSide_of_called (env := envOf T e.scc e.ml [] e.c) ?_ ?_ ?_ nm hcal htrap
  · intro a n hn
    by_cases hab : a = e.b
    · exact ⟨nd, by rw [ovr_need, if_pos hab, hnd]⟩
    · refine ⟨n, ?_⟩
      rw [ovr_need, if_neg hab]
      show needOf T e.scc e.ml e.top e.c a = some n
      rw [htop]
      exact hn
  · intro b k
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
`naryOK_of_run_pure_start` (`FinShapeStart.lean`), from `MeanTrap`. -/
theorem cls_of_run {T : Tab} (hT : HotOK T) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0) (hc0 : CacheOK c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {nm : Nomm} (hinl : T.inl e.b = some nm) {nd : NeedOrd} (hnd : tabNeed c e.b = some nd)
    (htrap : MeanTrap (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code nm) :
    ∃ sf, Cls (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) T.code false sf none nm :=
  ⟨true, Cls.of_side nm (clsSide_of_run hT htb hmem hls hc0 h he hk hinl hnd htrap) none⟩

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms clsSide_of_called
#print axioms clsSide_of_run
#print axioms cls_of_run
end Axioms
