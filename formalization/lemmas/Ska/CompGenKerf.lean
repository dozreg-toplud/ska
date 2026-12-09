import lemmas.Ska.CompGenFour0
import lemmas.Ska.CompKerfLC

/-!
# `+kerf` in the new tower (track B26)

`kerfLC` (`CompKerfLC.lean`) and `kerfLBM` (`CompDirectMCalK.lean`) give `+kerf` for the old relations
(`RunOKLC`, `RunOKLS`); `RunOKLS.toGen` turns the second into `RunOKGen` only for a result without fresh
entries, which the result of a `%6` (the fork's labels) is not.  **`kerf_runOKGen`** is `+kerf` for `RunOKGen`
itself, on `collG`'s pattern (`CompGenFour0.lean`): `+kerf` under `%next L th` from `g0`
(`kerf_specL`: the block `out = g0.bo` with `+kern`'s ops for `L`'s sure part before `hop th`, `pro =
g0.re`, `+kern`'s ops in front of every entry's block, `KernPW`), then the rest under `%next
(lazy-from-reg pro) (jmp0 out)` in `RunOKGen` with `GrowR`, give `RunOKGen` under `%next L th` with the
witness `kernWit pro`, any flag: the fronts at `L`'s entries are the state-level `FrontsS` (the ops
read `pro`, fresh, which the witness holds: `kernPW_fill`), the semantics through the block `out`
(`kerfLC`'s `conv`).  The first block of a `%6` that `+kerf`s at a goal with entries (`sixNextLC`'s
second step; `Glue.ParkSix`, B25's notes 7.1).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`+kerf` in front of the rest, `RunOKGen`** (the new tower's `kerfLC`): `+kerf` of `⟨L, th⟩` from
`g0` to `g2`, the rest under `%next (lazy-from-reg pro) (jmp0 out)` from `g2` in `RunOKGen` with `GrowR`,
give `RunOKGen` under `%next L th` with the witness `kernWit pro`, any flag. -/
theorem kerf_runOKGen {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp} {g0 g2 g1 : Gen Map}
    {out pro : Nat} {nex : NextL S} {Q : Wit} {x : Bool}
    (hk : kerf (⟨L, th⟩ : NextL S) g0 = some ((out, pro), g2)) (G : PremG (Map := Map) L th g0)
    (hnd : ((entries L).map Prod.fst).Nodup) (Gu : GrowR g2 g1)
    (R : RunOKGen lib N P f (ofSure (lazyReg pro : Sure S)) (jmp0 out) Q false g2 g1 nex) :
    RunOKGen lib N P f L th (kernWit pro) x g0 g1 nex := by
  have d0 : g0.drop = false := G.drop
  have hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩ :=
    fun e he => ⟨(G.goal.lab e he).2.1, let ⟨B, _, hb⟩ := (G.goal.lab e he).2.2; ⟨B, _, hb⟩⟩
  obtain ⟨rfl, rfl, b2, dr2, l2, PF, G2, ⟨A0, hB0, P0⟩, hE, hO, c0, crng⟩ :=
    kerf_specL hk d0 G.cb G.up G.goal.jmp.1 G.goal.jmp.2 hlab hnd
  have e2 : entries (ofSure (lazyReg g0.re : Sure S)) = [] := entries_ofSure _
  have Re : Ext g2 g1 := ⟨R.re, R.bo, R.drop, fun o ho => R.keep o ho (by rw [e2]; simp)⟩
  have rl := R.re
  have bl := R.bo
  have hth : th.args = [] := G.ta
  have lab' : ∀ e ∈ entries nex.laz, g2.bo ≤ e.1 := fun e he =>
    (R.labs e he).1.elim (fun h => by rw [e2] at h; cases h) (fun h => h.1)
  have nG : ∀ e ∈ entries nex.laz, e.1 ∉ (entries L).map Prod.fst := fun e he hm => by
    obtain ⟨e0, he0, e1⟩ := List.mem_map.mp hm
    have := (G.goal.lab e0 he0).2.1
    have := lab' e he
    omega
  have hcf2 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ y, y < g2.re → HoonMap.get cf y = HoonMap.get g2.cond y := fun cf hcf y hy =>
    (hcf y (by omega)).trans (R.cfr.get_lt hy)
  have hfill : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ {sur : Sure S} {A : List Pole} {o : Nat}, KernPW (Map := Map) g0.re g2.cond (g0.re + 1) g2.re o sur A →
      Distinct sur.ned → (∀ y, NMem sur.ned y → y < g0.re ∧ HoonMap.get g0.cond y = Option.none) →
      ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) (gul : Noun) (st : σ) (t : Trace)
        (R : Map (Option Noun)) (v : Noun), SkaModel.read g0.re R = some v →
      (FitsS sur v → ∃ R', Runs lib O c gul st t (A.map (renPole (unproxy cf))) R R' ∧ HoldsS sur R' v ∧
        ∀ y, (y < g0.re + 1 ∨ (g2.re ≤ y ∧ y ≠ g0.re)) → ¬ NMem sur.ned y →
          SkaModel.read y R' = SkaModel.read y R) ∧
      (¬ FitsS sur v → Crashes lib O c gul st t (A.map (renPole (unproxy cf))) R) :=
    fun cf hcf sur A o KP hd hsl' => kernPW_fill KP (by omega) hd (fun y hy => (hsl' y hy).1)
      (by rw [hcf2 cf hcf _ (by omega)]; exact c0)
      (fun y hy => by
        rw [hcf2 cf hcf _ (by have := (hsl' y hy).1; omega), PF.get_lt (hsl' y hy).1]; exact (hsl' y hy).2)
      (hcf2 cf hcf)
      (fun y a b => by
        rcases crng y (by omega) with e | ⟨tag, e⟩
        · exact Or.inl (unproxy_none (by rw [hcf2 cf hcf y b]; exact e))
        · exact Or.inr (by simp only [unproxy, hcf2 cf hcf y b, e]))
  have dreg : ∀ s v d w y, kernWit g0.re s v d w → NMem d y → g0.re ≤ y ∧ y < g1.re := by
    intro s v d w y hq hy
    obtain ⟨rfl, rfl⟩ := hq
    simp only [NMem] at hy; subst hy; exact ⟨Nat.le_refl _, by omega⟩
  -- the fronts at the state level: `+kern`'s ops at an entry read `pro`, which the witness holds
  have FS : FrontsS (Map := Map) (kernWit g0.re) x g0 g1 L nex := by
    intro e he
    obtain ⟨A, hA, KP⟩ := hE e he
    have hlt := (G.goal.lab e he).2.1
    refine ⟨A, fun B fin hb => by rw [Re.2.2.2 _ (by omega)]; exact hA B fin hb,
      fun cf hcf => Or.inr ⟨fun hm => nG _ ((List.mem_map.mp hm).choose_spec.1)
        (by rw [(List.mem_map.mp hm).choose_spec.2]; exact List.mem_map_of_mem he), ?_⟩⟩
    refine ⟨fun y hy => by simp [Sure.bunt, NMem] at hy, fun s v d w _ y _ hy => by simp [Sure.bunt, NMem] at hy,
      fun s v d w _ _ => fitsS_bunt s, fun lib σ O c gul st t R0 s v d w hq _ hd _ => ?_⟩
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨F1, F2⟩ := hfill cf hcf KP (G.goal.eregs e he).1
      (fun y hy => ⟨(G.goal.eregs e he).2 y hy, G.ec e he y hy⟩) lib σ O c gul st t R0 w hd
    refine ⟨fun fv => ?_, F2⟩
    obtain ⟨R2, r2, hh2, k2⟩ := F1 fv
    refine ⟨R2, r2, hh2, fun y hy hn' => k2 y ?_ hn'⟩
    rcases hy with h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
    · simp only [NMem] at h; subst h; exact Or.inl (by omega)
  -- the shared part of the two `sem` clauses: through the block `out`
  have conv : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ (c : Straight Map) (ned : Need) (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (gul : Noun)
        (st : σ) (t tm : Trace) (s : Noun) (regs : Map (Option Noun)),
      (∀ o, g0.bo ≤ o → o < g1.bo → o ∉ (entries nex.laz).map Prod.fst →
        HoonMap.get c.blocks o = (HoonMap.get g1.blocks o).map (unproxyBlob cf)) →
      NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned →
      Forall2 (FrameRel lib (ν st)) t tm → ∀ r,
      GoalSemCMD lib O c gul Inv ν
        (KeepN g2.re (SuOf nex.laz) (fun y => NMem (ofSure (lazyReg g0.re : Sure S)).sure.ned y) ned)
        st regs t tm nex.th (ofSure (lazyReg g0.re : Sure S)).sure (jmp0 g0.bo) (Q s) r →
      GoalSemCMD lib O c gul Inv ν (KeepN g0.re (SuOf nex.laz) (fun y => NMem L.sure.ned y) ned) st regs t tm
        nex.th L.sure th (kernWit g0.re s) r := by
    intro cf hcf c ned σ Inv ν O gul st t tm s regs ag1 hned htr r Gi
    have hbo : HoonMap.get c.blocks g0.bo = some ⟨[], A0.map (renPole (unproxy cf)), Termin.hop th⟩ := by
      rw [ag1 g0.bo (Nat.le_refl _) (by omega) (fun hm => by
        obtain ⟨e, he, e1⟩ := List.mem_map.mp hm; have := lab' e he; omega), Re.2.2.2 _ (by omega), hB0]
      simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, renJmp_nil _ hth]
    cases r with
    | one q => exact Gi
    | two t' => exact Gi
    | zero p =>
      obtain ⟨st1, R1, d1, w1, hI1, hν1, -, hp1, -, k1, e1⟩ := Gi.1 (fitsS_lazyReg _ p)
      obtain ⟨F1, F2⟩ := hfill cf hcf P0 G.goal.dist (fun y hy => ⟨G.goal.sregs y hy, G.nc y hy⟩)
        lib σ O c gul st1 t R1 p hp1
      refine ⟨fun fp => ?_, fun nf => ?_⟩
      · obtain ⟨R2, r2, hh2, k2⟩ := F1 fp
        have e2' : goJ lib O c gul st1 R1 t (jmp0 g0.bo) = goJ lib O c gul st1 R2 t th := by
          have := r2 [] (Termin.hop th)
          simp only [List.append_nil] at this
          rw [goJ_jmp0 _ _ _ _ hbo, this, execBlob_hop]
        refine ⟨st1, R2, Need.this g0.re, p, hI1, hν1, ⟨rfl, rfl⟩, hh2.1,
          (k2 g0.re (Or.inl (by omega)) (fun hm => by have := G.goal.sregs _ hm; omega)).trans hp1,
          fun y hy => ?_, e1.trans e2'⟩
        rcases hy with ⟨h1, h2⟩ | ⟨_, h2⟩
        · have hy' : y < g0.re + 1 ∨ (g2.re ≤ y ∧ y ≠ g0.re) := by
            rcases h1 with h | h
            · exact Or.inl (by omega)
            · rcases hned y h with h' | h' | h'
              · exact Or.inr ⟨by omega, by omega⟩
              · exact h'.elim
              · exact Or.inl (by omega)
          rw [k2 y hy' h2]
          exact k1 y (KeepN.step (Or.inl ⟨h1, h2⟩) hned (by omega) (fun z hz => by
            simp only [ofSure, sure_mk, lazyReg, NMem] at hz; subst hz; exact Or.inr ⟨by omega, by omega⟩))
        · exact h2.elim
      · exact ⟨Tone.two t, st1, hI1, hν1, by
          rw [e1, goJ_jmp0 _ _ _ _ hbo]
          have := F2 nf [] (Termin.hop th)
          simp only [List.append_nil] at this
          exact this, ToneRel.two (frames_mono hν1 htr)⟩
  refine { re := by omega, bo := by omega, drop := Re.2.2.1.trans dr2,
           keep := fun o ho hn' => by rw [Re.2.2.2 o (by omega), hO o ho hn'],
           grow := (G2.toR.trans Gu).toG, cfr := PF.1.trans R.cfr, lo := R.lo, hi := R.hi,
           ent := ?_, regs := fun y hy => ?_, dist := R.dist,
           eregs := fun e he => ⟨(R.eregs e he).1, fun y hy => ?_⟩,
           labs := fun e he => ⟨Or.inr ⟨by have := lab' e he; omega,
             (R.labs e he).1.elim (fun h => (by rw [e2] at h; cases h)) (fun h => h.2)⟩, (R.labs e he).2⟩,
           labDisj := R.labDisj, dreg := dreg, ncond := R.ncond, econd := R.econd,
           fronts := fun e he => Or.inl (let ⟨F, hb, _⟩ := FS e he; ⟨F, hb⟩),
           nec := fun s hs hf => (R.nec s hs hf).anyGoal,
           front := FS.frontsG (by omega) hnd (fun ⟨e, he, hm⟩ => absurd hm (nG e he)) G.goal.sregs
             (fun e he hm => absurd hm (nG e he)) dreg,
           sem := ?_, semB := ?_ }
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, by rw [Re.2.2.2 _ (by simp only [jmp0]; omega)]; exact hB0, rfl, rfl⟩
  · rcases R.regs y hy with h | h
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; subst h; exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (R.eregs e he).2 y hy with ⟨e0, h0, _⟩ | h | h
    · rw [e2] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; subst h
      exact Or.inr (Or.inr ⟨Nat.le_refl _, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.2⟩)
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    exact conv cf hcf c ned σ Inv ν O gul st t tm s regs (ag st t).1 hned htr rt
      (R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s rt hI htr hs hm
        (fun st' t' => (ag st' t').restrict (by omega))
        (hned.toSure (by omega) (fun y hy h => by simp only [lazyReg, NMem] at hy; omega))
        regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rt, hm, Gi⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict (by omega))
      (hned.toSure (by omega) (fun y hy h => by simp only [lazyReg, NMem] at hy; omega))
      regs hh hn res hres
    exact ⟨rt, hm, conv cf hcf c ned σ Inv ν O gul st t tm s regs (ag st t).1 hned htr rt Gi⟩

/-- **The first step of `sixNextLC` at `L` is `+kerf`** (for the branches `a`, `b`): `+leap` finds
nothing, the goal's forks and bonds ask something, and the branches are whole or the goal is `this`-only,
big or soft-forked. -/
def KerfStep (L : Lazy S) (a b : Nomm) : Prop :=
  leap L a b = some Option.none ∧ noneEquivalentL (mk Sure.bunt L.fork L.bond) = false ∧
    ((whole a && whole b) || thisOnly L || lazyBig (softLess noSoft L) || softFork noSoft (fun _ => false) L) = true

/-- **A `%6` whose first step is `+kerf`, at flat goals** (`NextG7` at `Flat` and `KerfStep`; track B26):
`+kerf` (`kerf_runOKGen`), then the `%6` at the entry-free goal `%next (lazy-from-reg pro) (jmp0 out)`
(`sixNextLC_fork_free`, `runLC_six_nextE`), which is `closed0_n6_ent`'s: a test in the class at
`%pick` (pure or hinted, track B29), the branches in `NextGC0`.  No goal entry re-pointed (`+kern` puts ops in front). -/
theorem nextG7_sixKerf (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fc fa fb : Noun}
    {c a b : Nomm} (M : MinkC6 lib P f fc fa fb) (Hc : DoneGS S Map lib N env P fc c true)
    (Ha : NextGC0 (S := S) (Map := Map) lib N env P fa a) (Hb : NextGC0 (S := S) (Map := Map) lib N env P fb b) :
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ KerfStep L a b) lib N env P f (Nomm.n6 c a b) := by
  intro sup region g0 g1 L th nex G hE hT hr
  obtain ⟨hF, hl, hne, hkc⟩ := hE
  have hnd : ((entries L).map Prod.fst).Nodup := by
    rw [entries_flat hF]; exact (G.lu (0, L) (List.mem_cons_self ..)).1
  have hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩ :=
    fun e he => ⟨(G.goal.lab e he).2.1, let ⟨B, _, hb⟩ := (G.goal.lab e he).2.2; ⟨B, _, hb⟩⟩
  simp only [runLC, runLCG, runLCX, sixNextLC, hl, hne, hkc, Bool.not_false, if_true] at hr
  obtain ⟨⟨out, pro⟩, g2, hk, hr2⟩ := bind_some hr
  have hr3 : runLC env sup (Nomm.n6 c a b) (CGoalL.next (ofSure (lazyReg pro : Sure S)) (jmp0 out)) region g2 =
      some (nex, g1) := by
    rw [runLC_six_nextE env sup c a b (entries_ofSure _) (jmp0 out) region]
    exact (congrFun (sixNextLC_fork_free env.cod (runLC env sup c) (runLC env sup a) (runLC env sup b) c a b 1
      (lazyReg pro : Sure S) (jmp0 out) region) g2).symm.trans hr2
  obtain ⟨rfl, rfl, b2, dr2, l2, PF, G2, -, -, -, c0, -⟩ :=
    kerf_specL hk G.drop G.cb G.up G.goal.jmp.1 G.goal.jmp.2 hlab hnd
  have Pi : PremG (Map := Map) (ofSure (lazyReg g0.re : Sure S)) (jmp0 g0.bo) g2 :=
    premG_ofSure (by omega) G.goal.bo (by omega) trivial
      (fun r hr => by simp only [lazyReg, NMem] at hr; subst hr; exact ⟨by omega, c0⟩) trivial
      (dr2.trans G.drop) (G2.up G.up) (G.clr.growU G2) (PF.1.below G.cb)
  obtain ⟨Qi, Ri, GRi, Resi, Ti, Ei⟩ := closed0_n6_ent lib N env M Hc Ha Hb Pi (entries_ofSure _) hr3
  have GR : GrowR g0 g1 := G2.toR.trans GRi
  have rl := Ri.re
  refine ⟨_, kerf_runOKGen hk G hnd GRi Ri, GR.toFrom, ca_not_repoint G.goal G.up GR,
    ⟨Resi.lu, Resi.cl, Resi.ecl, Resi.sa, fun e he y hy => ?_⟩, (kerf_tagCS hk hT).trans Ti, Ei⟩
  rcases Resi.eat e he y hy with ⟨e0, h0, _⟩ | h | h
  · rw [entries_ofSure] at h0; cases h0
  · simp only [ofSure, sure_mk, lazyReg, NMem] at h; subst h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, h.2⟩)

end Comp
end SkaModel
end Formalization
