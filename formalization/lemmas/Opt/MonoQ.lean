import lemmas.Opt.UnaryP

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track OPT, run one: the mono side of the invariant twin, and the poison certificate of `+compile-unary`

`lemmas/Opt/NaryQ.lean` keeps a predicate `Q` of the straights of `nary.cache` through the pokes.  This file does
the same for `mono.cache`, and proves the predicate "a poison certificate exists" of the straight of
`+compile-unary` with NO named premise of its own:

* `unary_some`: behind `+kerf` no jump of a block passes `~`.  The walk passes none (`PreOpt.some`); `+kerf`
  keeps the end of every block but its own (TOT's `kerf_retF`), and its own block ends in `%hop then.nex`, which
  passes no argument at all (TOT's `RunPost.th.args`, a theorem of `runBodyM_ret`).  There is no `+soft-done` on
  this path, so no `~` is ever made;
* `poisAnn_unary`: "no jump passes `~`" gives the flat certificate at the empty set, which the renaming and the
  chase of `+to-straight` carry (`PoisFlatV.ren`, `poisAnn_rename`, on TOT's `toStraightF_spec`);
* **`unaryP_pois : WalkPre → UnaryP (fun s => ∃ W, PoisAnn (HoonMap.get s.blocks) W)`**;
* `InvQM Q P`: `InvQ Q` and `P` of every straight of `mono.cache`; **`pokeKeepsQMI`**, `fastKeepsQM`,
  `invQM_emptyN`: the pokes keep it, from `InvQM` at the state before alone (it holds `InvXN`);
* **`pokeKeepsPoisM`**: the instance at the poison certificate of both caches.

Rows (EXECUTED, the 25 sets, 1253 walks at mono `&`): `then.nex` passes no argument 0 false; no jump of the walk
or of the state behind `+kerf` passes `~` 0 false; control "no jump of the walk passes an argument" false at 454.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Opt

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total Formalization.SkaModel.Total.OptP
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The straight of `+compile-unary` has a poison certificate -/

/-- **Behind `+kerf` no jump of a block passes `~`**, under the statics of the run at mono `&`. -/
theorem unary_some {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL LS} {s1 s2 : GenSf TM}
    {o sub : Nat} (hsnd : SndOK snd) (hh : Hinted env.cod nm) (hc : CalledM env nm) (hx : Axis10 nm)
    (e1 : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hP : PreOpt nex s1) (e2 : kerfS nex s1 = some ((o, sub), s2)) :
    ∀ k b j, HoonMap.get s2.g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args := by
  obtain ⟨nex', s1', e1', post⟩ := runBodyM_ret hsnd hh hc hx
  rw [e1] at e1'; cases e1'
  have hs1 : NoPart s1 := fun l => by rw [(unary_noSoft e1 e2).2.1]; exact HoonMap.get_empty l
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  obtain ⟨p, g2, eq, kR, hp, -, hfin, hown⟩ := kerf_retF (nex := nex) post.need.look0L post.need.regsL
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).2.1.blk)
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).1) post.th.hop
  have e2' : kerfS nex s1 = some (p, ⟨g2, s1.soft, s1.sofp⟩) := by
    rw [kerfS_lift nex s1 hs1]; simp [Comp.liftS, eq]
  rw [e2] at e2'; cases e2'
  cases hp
  have hd2 : g2.drop = false := by rw [kR.keep.drop]; exact hd1
  intro k b j hk hj
  by_cases ek : k = s1.g.bo
  · subst ek
    have hf := (hown.resolve_left (by rw [hd2]; exact Bool.false_ne_true)) b hk
    rw [hf] at hj
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    rw [post.th.args]
    exact List.not_mem_nil
  · obtain ⟨b0, h0, ef⟩ := hfin k b hk ek
    rw [← ef] at hj
    exact hP.some k b0 j h0 hj

/-- **"No jump passes `~`" gives a poison certificate of the straight of `[%this sub]`.** -/
theorem poisAnn_unary {cond : TM (Nat × List Nat)} {blocks : TM Blob} {sub o : Nat} {str : Straight TM}
    (hsome : ∀ k b j, HoonMap.get blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args)
    (h : toStraightF cond blocks (Need.this sub) o = some str) :
    ∃ W, Glue.PoisAnn (HoonMap.get str.blocks) W := by
  obtain ⟨start, hs, -, hren⟩ := Total.toStraightF_spec h
  have get' : ∀ k b, HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k = some b →
      ∃ k', HoonMap.get blocks k' = some b := by
    intro k b hk
    rw [HoonMap.get_put] at hk
    by_cases k0 : k = 0
    · rw [if_pos k0] at hk
      cases hk
      exact ⟨o, hs⟩
    · rw [if_neg k0, HoonMap.get_del] at hk
      by_cases ko : k = o
      · rw [if_pos ko] at hk
        cases hk
      · rw [if_neg ko] at hk
        exact ⟨k, hk⟩
  have hZ : PoisFlatV (HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start)) (fun _ => False) := by
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ hz => hz, fun _ _ _ _ _ _ _ hz => hz, fun _ _ _ _ _ hz => hz⟩
    intro o1 b j bt a hb hj hbt ha hz
    rcases hz with h0 | ⟨_, _, hf⟩
    · obtain ⟨k', hk'⟩ := get' o1 b hb
      exact hsome k' b j hk' hj (h0 ▸ (List.of_mem_zip ha).2)
    · exact hf
  exact ⟨_, poisAnn_rename (poisAnn_of_flatV (hZ.ren (fun _ _ _ hz => hz))) hren⟩

/-- **The straight of one run of `+compile-unary` has a poison certificate**, under "the walk gives `PreOpt`". -/
theorem unaryP_pois (hW : WalkPre) : UnaryP (fun s => ∃ W, Glue.PoisAnn (HoonMap.get s.blocks) W) := by
  intro env code nm str hes hno hh hc hx h
  unfold unaryText at h
  obtain ⟨⟨nex, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, e2, h⟩ := Option.bind_eq_some_iff.mp h
  have e3 : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := h
  exact poisAnn_unary (unary_some (sndOK_sndOf code) hh hc hx e1 (hW env code nm nex s1 hes hno hh hc hx e1) e2) e3

/-! ## The invariant twin on the mono side -/

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`InvQ Q` with a predicate `P` of the straights of `mono.cache`.** -/
structure InvQM (Q : Bell → Straight TM → Prop) (P : Straight TM → Prop) (lib : Lib) (RG : R → Prop)
    (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  q : InvQ Q lib RG st
  m : ∀ b s, Treap.get st.cache.mono b = some s → P s

/-- **The compile step of a poke keeps `P` of `mono.cache` when it returns**: `+compiled-mono` adds the straight
of `+compile-unary`, `+compiled-nary` adds nothing. -/
theorem stepKeepsMono {P : Straight TM → Prop} {A : Arms M TM (JX M R) H (CRX M)}
    (hA : StepArms A) {lib : Lib} {RG : R → Prop} (hP : OptInvP M R P lib)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st)
    (hMc : ∀ b s, Treap.get st.cache.mono b = some s → P s) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    ∀ b' s, Treap.get p.2.cache.mono b' = some s → P s := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show ∀ b' s, Treap.get p0.2.mono b' = some s → P s
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv
  have hB := hJ.scan.invB
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hMc
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hbc := (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨e0, he0⟩ := hbc
      have hnb : realOf st.long.code b = some e0.nomm := by
        unfold realOf
        rw [he0]
        rfl
      unfold unaryArmX at hu
      obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hu
      have hok : P w.1 :=
        hP st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) q.1 b e0.nomm hB hJ.cover
          hJ.callsIn hJ.flags hnb hS' hcls hJ.inl hJ.nary hJ.cok w hw
      subst e
      intro b' s0 hb
      simp only [Treap.get_put] at hb
      split at hb
      · cases hb
        exact hok
      · exact hMc b' s0 hb
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hMc
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      have em : u.2.mono = st.cache.mono := by
        unfold sccArmX at hu
        split at hu
        · cases hu
          rfl
        · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hu
          rfl
      intro b' s hb
      have hb' : Treap.get u.2.mono b' = some s := hb
      rw [em] at hb'
      exact hMc b' s hb'

/-- **A `%dire` poke keeps `InvQM` when it returns.** -/
theorem direKeepsQM {Q : Bell → Straight TM → Prop} {P : Straight TM → Prop} (hQ : MemberQ Q)
    {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt) (hP : OptInvP M R P lib)
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvQM (M := M) (H := H) Q P lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvQM Q P lib RG st' := by
  refine ⟨direKeepsQ hQ hA hsoft ho hN opt hI.q hp, ?_⟩
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepKeepsMono hA hP opt hI.q.n hI.m hp1

/-- **A `%full` poke keeps `InvQM` when it returns.** -/
theorem fullKeepsQM {Q : Bell → Straight TM → Prop} {P : Straight TM → Prop} (hQ : MemberQ Q)
    (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib}
    {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hfast : FastOK env RG) (hX : RegsOK RG X) (hsoft : SoftRetX M R lib sccFuelX)
    (ho : OptInvX M R lib) (hN : MemberOpt) (hP : OptInvP M R P lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvQM (M := M) (H := H) Q P lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hA : StepArms (armsXC A0 env jet fold frozen X)) : InvQM Q P lib RG st' := by
  refine ⟨fullKeepsQ hQ A0 hfast hX hsoft ho hN opt hI.q hp hA, ?_⟩
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXN lib RG ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    ⟨scanKeepsD A0 hfast hX hI.q.n.inv hk, hI.q.n.nary⟩
  split at hp
  · cases hp
    exact hI.m
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepKeepsMono hA hP opt hI1 hI.m hp1

/-- **A `%fast` poke keeps `InvQM Q P lib RGN` when it returns**: the cache is kept or dropped. -/
theorem fastKeepsQM {Q : Bell → Straight TM → Prop} {P : Straight TM → Prop}
    (Ar : Arms M TM (JX M Total.Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvQM (M := M) (H := H) Q P lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvQM Q P lib RGN st' := by
  refine ⟨fastKeepsQ Ar hA opt hI.q hp, ?_⟩
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  intro b s hb
  have hb' : Treap.get q.2.mono b = some s := hb
  rcases hc with e | e
  · rw [e] at hb'
    exact hI.m b s hb'
  · rw [e] at hb'
    simp [dropCache, Treap.get_empty] at hb'

/-- **The two pokes that the interpreter issues keep `InvQM Q P lib RGN`** on the instance. -/
theorem pokeKeepsQMI {Q : Bell → Straight TM → Prop} {P : Straight TM → Prop} (hQ : MemberQ Q) (hU : UnaryP P)
    (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {lib : Lib} {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvQM (M := M) (H := H) Q P lib RGN) where
  dire := fun _ _ _ _ _ hI hp =>
    direKeepsQM hQ (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF)
      (optInvP_of hU hsoft) opt hI hp
  full := fun _ _ _ _ _ hI hp =>
    fullKeepsQM hQ _ (fastOK_N hrf) regsOK_N hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF)
      (optInvP_of hU hsoft) opt hI hp (stepArms_I A0 env fold frozen)

/-- **The empty state has `InvQM Q P lib RGN`**, for every `Q` and `P`. -/
theorem invQM_emptyN (Q : Bell → Straight TM → Prop) (P : Straight TM → Prop) (lib : Lib) (hot : H) :
    InvQM (M := M) Q P lib RGN (emptyN hot) :=
  ⟨invQ_emptyN Q lib hot, fun b s h => by simp [emptyN, Treap.get_empty] at h⟩

/-- "A poison certificate exists", of a straight. -/
def PoisQ (s : Straight TM) : Prop := ∃ W, Glue.PoisAnn (HoonMap.get s.blocks) W

/-- **The pokes keep "every straight of `nary.cache` and of `mono.cache` has a poison certificate"** on the
instance: the nary side under the premises of `memberQ_pois`, the mono side under `WalkPre` alone. -/
theorem pokeKeepsPoisM (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs}
    {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSR : SoftRum) (hPF : PesFlat)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt)
      (InvQM (M := M) (H := H) (fun _ => PoisQ) PoisQ lib RGN) :=
  pokeKeepsQMI (memberQ_pois hWN hC hS hP hSR hPF) (unaryP_pois hW) A0 hrf hsoft hW hWN
    (finishOpt_of_steps hC hS hP) opt

end Formalization.SkaModel.Opt

#check @Formalization.SkaModel.Opt.unary_some
#check @Formalization.SkaModel.Opt.unaryP_pois
#check @Formalization.SkaModel.Opt.pokeKeepsQMI
#check @Formalization.SkaModel.Opt.pokeKeepsPoisM
#print axioms Formalization.SkaModel.Opt.unaryP_pois
#print axioms Formalization.SkaModel.Opt.stepKeepsMono
#print axioms Formalization.SkaModel.Opt.fastKeepsQM
#print axioms Formalization.SkaModel.Opt.pokeKeepsQMI
#print axioms Formalization.SkaModel.Opt.invQM_emptyN
#print axioms Formalization.SkaModel.Opt.pokeKeepsPoisM
