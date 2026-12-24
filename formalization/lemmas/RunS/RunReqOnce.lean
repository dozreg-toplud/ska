import lemmas.RunS.RunEmptyTable
import lemmas.RunS.RunSoftShape
import lemmas.Total.PreOptN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (REQ-ONCE): the parts of the recorded requests of an open call are at different axes

Track RN1, run forty-one, 2026-12-23.  `+soft-emit` asserts, of the parts (`tops`) that the cuts of the recorded
requests of an open call hand on, that no axis is there twice (the fold `tagsOnce`; field `once` of `RetPre`,
`lemmas/RunS/RunSoftRet.lean`; track FIN's structure `RetGap`, which had it too, is gone).  At the state that
`+run` hands back it is no new fact: it follows from (REQ-NODES) (`ReqN`, `lemmas/RunS/RunHop.lean`: the nodes of
the recorded requests of an open call are pairwise apart), which is a theorem of `+run` (`run_reqN`,
`lemmas/RunS/RunSoftShape.lean`), through `reqs_apart` (`lemmas/RunS/RunSoftTries.lean`: the parts of requests
whose nodes are pairwise apart are pairwise apart) and `under_refl` (a part is under itself, so parts that are
apart are at different axes).

`once_of_reqN`: of a state; `run_reqOnce`: at the state that `+run` toward `%done` hands back, `mono` `|`, under
the closure's four premises; `run_reqOnce_static`: from the first state, under the statics and `hsound`
(`lemmas/RunS/RunEmptyTable.lean`).

This is the `s1` half of the field: the walk of `+coerce-lazy` records requests too (track FIN carries the fact
across it).  A leaf: it imports `lemmas/Total` (for the first state, as `RunPreOptRead.lean` does) and is NOT
imported by `lemmas/RunS/All.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false

/-- A list without a number twice passes the fold (track TOT has the same as `Total.tagsOnce_of_nodup`). -/
theorem tagsOnce_nodup : ∀ (l : List Nat), l.Nodup → tagsOnce l = true
  | [], _ => rfl
  | x :: rest, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp [tagsOnce, h1, tagsOnce_nodup rest h2]

/-- **(REQ-ONCE) from (REQ-NODES)**: in a state whose recorded requests have nodes pairwise apart, the parts of
the recorded requests of every open call, in the order `+soft-emit` reads them (flopped), are at different
axes. -/
theorem once_of_reqN {s : GenSf TM} (h : ReqN s) : ∀ o e, HoonMap.get s.soft o = some e →
    tagsOnce ((e.req.reverse.flatMap (reqTops e.sur e.b.less)).map (·.1)) = true := by
  intro o e he
  have hp := h.1 o e he
  have hr : e.req.reverse.Pairwise (fun a b => NApart a.2.2.1 b.2.2.1) :=
    List.pairwise_reverse.2 (hp.imp NApart.symm)
  have ht := reqs_apart e.sur e.b.less _ hr
  apply tagsOnce_nodup
  rw [List.Nodup, List.pairwise_map]
  exact ht.imp (fun {a b} (hab : TApart a b) (e' : a.1 = b.1) => hab.1 (by rw [← e']; exact under_refl a.1))

/-- **(REQ-ONCE) is a theorem of `+run`**: at the state that `+run` toward `%done` hands back, at every nomm of
`Cls`, `mono` `|`, from a state that has (REQ-NODES). -/
theorem run_reqOnce (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ReqN s0) :
    ∀ o e, HoonMap.get s1.soft o = some e →
      tagsOnce ((e.req.reverse.flatMap (reqTops e.sur e.b.less)).map (·.1)) = true :=
  once_of_reqN (run_reqN (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre h0)

/-- **The same under the statics** (the closure at the empty table): from the first state of the walk, with
`EnvStat`, the class at any table and (SOUND) at the empty table. -/
theorem run_reqOnce_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    ∀ o e, HoonMap.get s1.soft o = some e →
      tagsOnce ((e.req.reverse.flatMap (reqTops e.sur e.b.less)).map (·.1)) = true :=
  run_reqOnce (gul := gul) env snd (fun _ => none) nm codeOK_empty (hst.empty hsound) (sureRead_empty env)
    (ClsG.code_irrel hcl) (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqN.ofNone fun o => by simp [GenSf.ofGen, HoonMap.get_empty])

#print axioms Formalization.SkaModel.RunSpec.once_of_reqN
#print axioms Formalization.SkaModel.RunSpec.run_reqOnce
#print axioms Formalization.SkaModel.RunSpec.run_reqOnce_static

end Formalization.SkaModel.RunSpec
