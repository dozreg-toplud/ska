import lemmas.RunS.RunSoftLeaves

/-! # The rest of `S1Pre` at the state that `+run` hands back (track RN1, thirty-first run, Fable 5.2, 2026-12-20)

The finish track's `S1Rest need s nex` (`lemmas/Fin/FinAdapt.lean`) holds the five facts that its `S1Pre` takes
beside `PreStS`: `pre` (`PreR` at the pending registers `PendP`), `tries` (`TriesAll`), `free` (the register
half of `EntOK.free`), `epi` (the kind 2 half of `NoPE`), `before` (the `Before` half of `StartOK.dom`).  This
file proves them at the state `s1` that `+run` toward `%done` hands back, in the forms of `S1Rest`, as far as
the clauses of the law of `+run` give them.

* `free` (PROVED, no new clause): `preStS_free`, `run_free`.  A register of the sure need or of the need of an
  entry at a block is written by nothing of the state ((ONCE), `Post.once`): so it is in the need of no recorded
  request and no op of the block of a bond defines it; it is no proxy (`Post.ncond`); and it is pending at no
  call, because the registers of the need are named once (`Post.nodup`).  The conclusion holds of EVERY open
  call, whether or not it reaches the block. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A register of the sure need or of the need of an entry is a register of the lazy need. -/
theorem mem_lazyRegs_of {l : Lazy LS} {o x : Nat} {sur : Sure LS}
    (hm : (x, sur) ∈ ((o, l.sure) :: l.ents.map fun e => (e.o, e.sure))) {d : Nat}
    (hd : d ∈ flattenNeed sur.ned) : d ∈ lazyRegs l := by
  have h2 : about (A 0) 0 l whole =
      (⟨0, l.sure, A 0, whole⟩ : Req) :: l.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req) := rfl
  show d ∈ (about (A 0) 0 l whole).flatMap fun q => flattenNeed q.sur.ned
  rw [h2]
  rcases List.mem_cons.1 hm with e | hm
  · cases e
    exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, hd⟩
  · obtain ⟨e, he, e2⟩ := List.mem_map.1 hm
    cases e2
    exact List.mem_flatMap.2 ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), hd⟩

/-- Two different members of a list that is pairwise in a symmetric relation are related. -/
theorem pairwise_sym_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb, hne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hne
      · rw [ea]; exact h1 b hb'
    · rcases List.mem_cons.1 hb with eb | hb'
      · rw [eb]; exact hs _ _ (h1 a ha')
      · exact pairwise_sym_mem hs h2 a ha' b hb' hne

/-- **The register half of `EntOK.free`** (`S1Rest.free` of the finish track, for every open call): a register
of the sure need at `then.nex`, or of the need of an entry at a block, read through the proxies, is no recorded
and no pending need register of an open call, and no op of the block of its bond defines it. -/
theorem preStS_free {s : GenSf TM} {nex : NextL LS} (R : PreStS s nex) (hO : Once s nex.laz) :
    ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      HoonMap.get s.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
        ¬ NdP (PendP s nex.laz) o2 e2 (unproxy s.g.cond d) ∧ ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
          unproxy s.g.cond d ∉ (bO2.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := by
  intro x sur hm hx d hd o2 e2 h2
  have hmem : d ∈ lazyRegs nex.laz := mem_lazyRegs_of hm hd
  have hN : NoDef s d := hO d hmem
  have hu : unproxy s.g.cond d = d := by unfold unproxy; rw [R.ncond d hmem]
  rw [hu]
  refine ⟨fun hn => ?_, fun bO2 hb hin => ?_⟩
  · rcases hn with ⟨q, hq, hdq⟩ | ⟨e, he, p, hp, _, hde⟩
    · exact hN.req o2 e2 h2 q hq hdq
    · have hne : (x, sur) ≠ (e.o, e.sure) := fun h => by
        have h1 : x = e.o := congrArg Prod.fst h
        rw [h1, hp] at hx; cases hx
      have hsym : ∀ a b : Nat × Sure LS, (∀ r ∈ flattenNeed a.2.ned, r ∉ flattenNeed b.2.ned) →
          ∀ r ∈ flattenNeed b.2.ned, r ∉ flattenNeed a.2.ned := fun a b h r hr hr' => h r hr' hr
      exact pairwise_sym_mem hsym R.apart _ hm _
        (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)) hne d hd hde
  · have h3 : ∀ l : List Pole, (l.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst =
        (l.filterMap Opt.aliasDst).map (unproxy s.g.cond) := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih =>
        have hp : Opt.aliasDst (renPole (unproxy s.g.cond) p) = (Opt.aliasDst p).map (unproxy s.g.cond) := by
          cases p <;> rfl
        simp only [List.map_cons, List.filterMap_cons, hp]
        cases Opt.aliasDst p <;> simp [ih]
    rw [h3] at hin
    obtain ⟨d', hd', e⟩ := List.mem_map.1 hin
    exact hN.blk_raw hb d' (List.mem_append_right _ (List.mem_append_right _ hd')) e

/-- `S1Rest.free` at the state that `+run` toward `%done` hands back, from `StOK s0` and the run of a nomm of
`Cls`. -/
theorem run_free (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      HoonMap.get s1.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s1.soft o2 = some e2 →
        ¬ NdP (PendP s1 nex.laz) o2 e2 (unproxy s1.g.cond d) ∧ ∀ bO2, HoonMap.get s1.g.blocks o2 = some bO2 →
          unproxy s1.g.cond d ∉ (bO2.body.map (renPole (unproxy s1.g.cond))).filterMap Opt.aliasDst :=
  preStS_free (run_preStS env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre)
    (run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre).1.once

end Formalization.SkaModel.RunSpec
