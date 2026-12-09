import lemmas.Ska.CondFamWalk
import lemmas.Ska.RunTotalReach
import lemmas.Ska.RawStFork
import lemmas.Ska.RawInvCLKUStepsS
import lemmas.Ska.ForkSpec

/-!
# `+fork` keeps the cond family (track CF1, 2026-12-09): the field `fork` of `CondStepOpen`

`+fork` (model `forkL`, `Ska/CompLazyRun.lean`) forks the lazy need of one `next` into two on the test register `rc`.
Per node of the tree `+fork-need` makes a JOIN block whose parameters are the node's registers and which hops to the
node's label; per entry `ob` of the tree `+insert-hop` turns the lazy block `ob` into an empty hop to a fresh `%brz`
block on a fresh proxy `p` of `rc` (a new entry `p -> [rc tag(ob)]` of `cond`), and moves its body and end to a fresh
label `oi2`, which the kids' joins hop to.

* `FkI bl0 F ρ bl bo`: the loop's invariant against the blocks `bl0` of its start, with a ghost map `ρ` from every
  label to the old label that OWNS it (the identity below the start's `bo`, the entry `ob` on the five labels made
  for it, the goal's target on the three labels of the root): every jump `u -> t` of the blocks is a path
  `ρ u ->* ρ t` of `bl0` (`edge`), and every definition of `bl0` at `(o, i)` is a definition at `(o', i)` with
  `ρ o' = o` (`site`: the body of `ob` at `oi2`).  So a path of the end from an old label to a label owned by `o`
  is a path of the start to `o` (`FkI.lift`): the PATH LEMMA.
* `TP F ρ bl z r`: `r` is a parameter of a block at a fresh label owned by `z` (the join of the node at `z`).
* `forkL_fkI`: `+fork` itself, from the one spec of `+fork` (`Comp.forkL_spec`, `Ska/ForkSpec.lean`, track M18: the
  invariant `FkX` and the joins `JoinsAt`).
* `gxd_fresh`, `condFam_fork_gxd`: the three hypotheses on `rc` below that are potential facts, from the potential
  of the state before `re` at a measure that counts the definitions.
* **`condFam_fork`**: the field `CondStepOpen.fork` (`Ska/CondFamRun.lean`) with four more hypotheses on the test
  register `rc` (the fresh register of `re`): `g0.re ≤ rc` (the run's `re` is past its start's; `CondFam` has the
  clause for `bo` only), and at the state before `re`: `rc` is defined in no block, is a register of no tree of the
  stack and of no req need (the potential at `re ≤ rc`).  The definition `rc` of the new proxies has the ORPHAN
  reason of `CondWhy` (the family reads no ghost mark since track CU4); the field's `GXl` is not read.
  An old entry keeps its reason: a definition at an entry's block is one at `oi2`, which no entry of the goal tree
  reaches (it is owned by `ob`); a register of the forked tree at `z` is a parameter of the join owned by `z`; an
  orphan stays one (`Orph.keepG` at `kur_forkL`'s count over the definitions).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## The invariant of `+fork`'s loop -/

/-- A definition is at a label that has a block. -/
theorem defSite_blk {bl : Map Blob} {r o : Nat} :
    ∀ {i : Option Nat}, DefSite bl r (o, i) → ∃ b, HoonMap.get bl o = some b
  | Option.none, ⟨b, hb, _⟩ => ⟨b, hb⟩
  | some _, ⟨b, _, hb, _⟩ => ⟨b, hb⟩

/-- **The invariant of `+fork`'s loop** against the blocks `bl0` of its start (labels below `F`), with the ghost
owner map `ρ`: the identity below `F`; every block and every jump's target below `bo`; every jump is a path of `bl0`
between the owners (`edge`); every definition of `bl0` is one at a label its label owns, at the same place of the
block, at a fresh label or the old one (`site`). -/
structure FkI (bl0 : Map Blob) (F : Nat) (ρ : Nat → Nat) (bl : Map Blob) (bo : Nat) : Prop where
  id : ∀ u, u < F → ρ u = u
  lab : ∀ u b, HoonMap.get bl u = some b → u < bo
  tg : ∀ u b j, HoonMap.get bl u = some b → j ∈ getJmps b.fin → j.there < bo
  edge : ∀ u b j, HoonMap.get bl u = some b → j ∈ getJmps b.fin → RFrom bl0 (ρ u) (ρ j.there)
  site : ∀ df o i, DefSite bl0 df (o, i) → ∃ o', DefSite bl df (o', i) ∧ ρ o' = o ∧ (F ≤ o' ∨ o' = o)

/-- **`r` is a parameter of a block at a fresh label that `z` owns** (the join `+fork-need` makes for the node at
`z`). -/
def TP (F : Nat) (ρ : Nat → Nat) (bl : Map Blob) (z r : Nat) : Prop :=
  ∃ o', F ≤ o' ∧ (∃ b, HoonMap.get bl o' = some b ∧ r ∈ b.par) ∧ ρ o' = z

section Inv
variable {bl0 : Map Blob} {F rc : Nat}

/-- **The path lemma**: a path of the blocks is a path of the start's blocks between the owners. -/
theorem FkI.lift {ρ : Nat → Nat} {bl : Map Blob} {bo : Nat} (h : FkI bl0 F ρ bl bo) {x z : Nat}
    (p : RFrom bl x z) : RFrom bl0 (ρ x) (ρ z) := by
  induction p with
  | refl => exact RFrom.refl _
  | step hb hj _ ih => exact (h.edge _ _ _ hb hj).trans ih

end Inv

/-! ## The loop -/

/-- **`+fork` against the blocks of its start** (track CF1; from `Comp.forkL_spec`, track M18): an owner map `ρ` with
the loop's invariant at the end (so `FkI.lift`: no new path between old labels, and a path to a fresh label is a path
to its owner); `cond` gains only entries whose definition is `rc`; every register of the forked tree at the label `z`
is a parameter of a block at a fresh label that `z` owns. -/
theorem forkL_fkI {nex : NextL S} {rc : Nat} {g g' : Comp.Gen Map} {x : NextL S × NextL S}
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g')) (hd : g.drop = false)
    (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo)
    (ht : ∀ u b j, HoonMap.get g.blocks u = some b → j ∈ getJmps b.fin → j.there < g.bo)
    (he : ∀ e ∈ entries nex.laz, e.1 < g.bo) (hth : nex.th.there < g.bo) :
    ∃ ρ, FkI g.blocks g.bo ρ g'.blocks g'.bo ∧
      (∀ k v, HoonMap.get g'.cond k = some v → HoonMap.get g.cond k = some v ∨ v.1 = rc) ∧
      ∀ e ∈ treeEs nex.laz nex.th.there, ∀ r ∈ flattenNeed e.2.sure.ned, TP g.bo ρ g'.blocks e.1 r := by
  obtain ⟨-, -, -, -, St⟩ := Comp.forkL_spec e
  obtain ⟨ρ, X, J⟩ := St hd hl he
  have hb0 := X.bo
  -- every jump of the end: to a label below `bo`, a path of the start between the owners
  have JP : ∀ u b j, HoonMap.get g'.blocks u = some b → j ∈ getJmps b.fin →
      j.there < g'.bo ∧ RFrom g.blocks (ρ u) (ρ j.there) := by
    intro u b j hb hj
    by_cases hu : u < g.bo
    · rcases X.old u hu with e0 | ⟨-, b0, v, -, e1, -, hv, rv⟩
      · rw [e0] at hb
        have := ht u b j hb hj
        exact ⟨by omega, by rw [X.id u hu, X.id _ this]; exact RFrom.one hb hj⟩
      · rw [e1] at hb; cases hb
        simp only [getJmps, jmp0, List.mem_singleton] at hj; subst hj; dsimp only
        exact ⟨hv, by rw [rv, X.id u hu]; exact RFrom.refl _⟩
    · rcases X.new u b (by omega) hb with ⟨ned, t, rfl, ⟨htb, hr⟩ | ⟨rfl, hr⟩⟩ | ⟨as, j', rfl, hj', hr⟩ |
          ⟨p, k0, k1, rfl, h0, h1, r0, r1⟩ | ⟨c, rfl, hc⟩
      · simp only [getJmps, jmp0, List.mem_singleton] at hj; subst hj; dsimp only
        exact ⟨htb, by rw [hr]; exact RFrom.refl _⟩
      · simp only [getJmps, jmp0, List.mem_singleton] at hj; subst hj; dsimp only
        exact ⟨by omega, by rw [hr, X.id _ hth]; exact RFrom.refl _⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; dsimp only
        exact ⟨hj', by rw [hr]; exact RFrom.refl _⟩
      · simp only [getJmps, jmp0, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> dsimp only
        · exact ⟨h0, by rw [r0]; exact RFrom.refl _⟩
        · exact ⟨h1, by rw [r1]; exact RFrom.refl _⟩
      · have := ht _ c j hc hj
        exact ⟨by omega, by rw [X.id _ this]; exact RFrom.one hc hj⟩
  refine ⟨ρ, ⟨X.id, X.lab, fun u b j hb hj => (JP u b j hb hj).1, fun u b j hb hj => (JP u b j hb hj).2,
    fun df o i hs => ?_⟩, fun k v hv => ?_, fun z hz r hr => ?_⟩
  · cases i with
    | none =>
      obtain ⟨b, hb, hp⟩ := hs
      have ho := hl o b hb
      refine ⟨o, ?_, X.id o ho, Or.inr rfl⟩
      rcases X.old o ho with e0 | ⟨-, b0, v, e0, e1, -⟩
      · exact ⟨b, by rw [e0, hb], hp⟩
      · rw [hb] at e0; cases e0
        exact ⟨_, e1, hp⟩
    | some i =>
      obtain ⟨b, op, hb, hi, hdf⟩ := hs
      have ho := hl o b hb
      by_cases hc : HoonMap.get g'.blocks o = some b
      · exact ⟨o, ⟨b, op, hc, hi, hdf⟩, X.id o ho, Or.inr rfl⟩
      · obtain ⟨w, w1, -, w3, w4⟩ := X.site o b ho hb hc
        exact ⟨w, ⟨_, op, w4, hi, hdf⟩, w3, Or.inl w1⟩
  · rcases X.cond k with e0 | ⟨-, -, a, t, -, -, e1⟩
    · exact Or.inl (by rw [← e0]; exact hv)
    · rw [e1] at hv; cases hv; exact Or.inr rfl
  · obtain ⟨o', h1, h2, t, h3⟩ := J z hz
    exact ⟨o', h1, ⟨_, h3, hr⟩, h2⟩

/-! ## The field -/

section Field
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **`+fork` keeps `CondFam`** (track CF1): the field `fork` of `CondStepOpen` (`re` and `+fork` as one step, the
family before `re`), with four more hypotheses on the test register `rc`: it is past the run's start (`hre`), and
before `re` it is defined in no block (`hnd`), a register of no tree of the stack (`hnt`) and of no req need
(`hnq`).  The field's `GXl s.g.re (sarR nex.laz)` is not read. -/
theorem condFam_fork (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map)
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0)
    (e0 : liftS (re : CM Map Nat) s0 = some (rc, s)) (hl : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s'))
    (hre : g0.re ≤ rc) (hnd : ¬ Defd s0.g.blocks rc)
    (hnt : ∀ z, rc ∉ elsV ((nex.goal, R, γ) :: Gs) z) (hnq : rc ∉ reqPot s0.soft) :
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s' := by
  obtain ⟨g1, e0', rfl⟩ := liftS_some e0
  obtain ⟨g', e'', rfl⟩ := liftS_some e
  have e' : (forkL nex rc : CM Map (NextL S × NextL S)) g1 = some (x, g') := e''
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e0'
  obtain ⟨hrc, hg1⟩ := e0'
  have b1 : g1.blocks = s0.g.blocks := by rw [← hg1]
  have o1 : g1.bo = s0.g.bo := by rw [← hg1]
  have c1 : g1.cond = s0.g.cond := by rw [← hg1]
  have r1 : g1.re = s0.g.re + 1 := by rw [← hg1]
  have R1 : RG g1 := by rw [← hg1]; exact ⟨hc.rg.drop, hc.rg.rk, hc.rg.lab, hc.rg.ar, hc.rg.two⟩
  have hl' : LL nex.laz g1 := hl
  have jfs : ∀ j, JFit s0.g j → JFit g1 j := fun j hj => by rw [← hg1]; exact hj
  have jth : JFit g1 nex.th := jfs _ (hc.jf _ (List.mem_cons_self ..) nex.th (List.mem_singleton_self _))
  obtain ⟨R', Fr', hth0, hth1, -, ⟨gm, hgm1, hgm2, barg, FJ'⟩, -, -⟩ := rg_forkL nex rc R1 jth (fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he; exact hl'.2 p hp) e'
  obtain ⟨ρ, I, hcd, PT⟩ := forkL_fkI e' R1.drop R1.lab (fun u b j hb hj => R1.jb u b (R1.lab u b hb) hb j hj)
    hl'.2 jth.2.1
  obtain ⟨hre1', hbo1', hcnt, -, -⟩ := kur_forkL rc dAx_defD nex g1 x g' hl' e'
  have hre1 : g1.re ≤ g'.re := hre1'
  have hcnt' : ∀ y, defD g' y + (sarR x.1.laz ++ sarR x.2.laz).count y ≤
      defD g1 y + (sarR nex.laz).count y + fr g1.re g'.re y := fun y => by
    have h : defD g' y + ([] : List Nat).count y + (sarR x.1.laz ++ sarR x.2.laz).count y ≤
        defD g1 y + ([] : List Nat).count y + (sarR nex.laz).count y + fr g1.re g'.re y := hcnt y
    simp only [List.count_nil, Nat.add_zero] at h
    exact h
  have hri : ∀ y ∈ sarR nex.laz, ∃ z, y ∈ elsV ((nex.goal, R, γ) :: Gs) z := fun y hy => by
    obtain ⟨z, hw⟩ := (tw_elEs_regs (γ := γ) (th := nex.th) (R := R)).mpr ⟨nex.laz, List.mem_cons_self .., hy⟩
    exact ⟨z, mem_elsV_cons.mpr (Or.inl hw)⟩
  have hro : ∀ df z, df ∈ elsV ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) z →
      df ∈ sarR x.1.laz ++ sarR x.2.laz ∨ ∃ z', df ∈ elsV ((nex.goal, R, γ) :: Gs) z' := fun df z hm => by
    rcases mem_elsV_cons.mp hm with hw | hm
    · obtain ⟨l, hl0, hy⟩ := tw_elEs_regs.mp ⟨z, hw⟩
      rw [List.mem_singleton] at hl0; subst hl0
      exact Or.inl (List.mem_append_left _ hy)
    rcases mem_elsV_cons.mp hm with hw | hm
    · obtain ⟨l, hl0, hy⟩ := tw_elEs_regs.mp ⟨z, hw⟩
      rw [List.mem_singleton] at hl0; subst hl0
      exact Or.inl (List.mem_append_right _ hy)
    rcases mem_elsV_cons.mp hm with hw | hm
    · obtain ⟨l, hl0, hw'⟩ := tw_elEs_next.mp hw
      rcases List.mem_cons.mp hl0 with rfl | hl0
      · exact absurd hw' tw_bunt_nil
      · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl0, hw'⟩))⟩
    · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inr hm)⟩
  have horph : ∀ df, Orph ((nex.goal, R, γ) :: Gs) g1.blocks g1.re (fun _ => reqPot s0.soft) df →
      Orph ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) g'.blocks g'.re
        (fun _ => reqPot s0.soft) df := fun df h =>
    Orph.keepG (s := ⟨g1, s0.soft⟩) (s' := ⟨g', s0.soft⟩) (ri := sarR nex.laz)
      (ro := sarR x.1.laz ++ sarR x.2.laz) h hre1 rfl (hcnt' df) hri (fun z hm => hro df z hm)
  have U : ∀ o o', ρ o' = o → (∀ e ∈ Labs (entries laz0), ¬ RFrom s0.g.blocks e o) →
      ∀ e ∈ Labs (entries laz0), ¬ RFrom g'.blocks e o' := fun o o' ho hn e he hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < g1.bo := by have := hc.lz p hp; have := hc.bo; omega
    have t := I.lift hr
    rw [I.id _ hlt, ho, b1] at t
    exact hn _ he t
  refine ⟨R', fun el hel j hj => ?_, ?_, (show g0.re ≤ g'.re by have := hc.re; omega), hc.lz, fun el hel t ht => ?_,
    fun hd' k df tag h1 h2 h3 => ?_⟩
  · simp only [List.mem_cons] at hel
    rcases hel with rfl | rfl | rfl | hel
    · have hj' : j = x.1.th := by simpa [NextL.goal, goalJmps] using hj
      obtain ⟨args, b, hb, hp, -⟩ := FJ'.b0
      rw [hj', hth0]
      exact jfit_of_get R' hb (by rw [hp]; rfl)
    · have hj' : j = x.2.th := by simpa [NextL.goal, goalJmps] using hj
      obtain ⟨args, b, hb, hp, -⟩ := FJ'.b1
      rw [hj', hth1]
      exact jfit_of_get R' hb (by rw [hp]; rfl)
    · simp only [goalJmps, List.mem_singleton] at hj; subst hj
      exact jth.fr Fr'
    · exact (jfs j (hc.jf el (List.mem_cons_of_mem _ hel) j hj)).fr Fr'
  · show g0.bo ≤ g'.bo
    have := hc.bo; have := Fr'.bo; omega
  · -- track CU9 (the pick clause): a `%pick` goal is one of the rest of the stack; its targets are old labels,
    -- their own owners, so no new path reaches them (`U`)
    simp only [List.mem_cons] at hel
    rcases hel with rfl | rfl | rfl | hel
    · cases ht
    · cases ht
    · cases ht
    · obtain ⟨w1, ⟨b, hb⟩, w3⟩ := hc.pk el (List.mem_cons_of_mem _ hel) t ht
      have tl : t < g1.bo := by rw [o1]; exact hc.rg.lab t b hb
      obtain ⟨b', hb', -⟩ := Fr'.par t b (by rw [b1]; exact hb)
      exact ⟨w1, ⟨b', hb'⟩, U t t (I.id t tl) w3⟩
  · rcases hcd k (df, tag) h1 with h | h
    · have h1' : HoonMap.get s0.g.cond k = some (df, tag) := by rw [← c1]; exact h
      rcases hc.why hc.rg.drop k df tag h1' h2 h3 with ⟨o, w1, ⟨b, hb⟩, w3, w4⟩ | ⟨w1, w2⟩
      · have ol : o < g1.bo := by rw [o1]; exact hc.rg.lab o b hb
        rcases w4 with ⟨i, hi⟩ | ⟨hvr, hv⟩
        · obtain ⟨o', s1, s2, s3⟩ := I.site df o i (by rw [b1]; exact hi)
          refine Or.inl ⟨o', ?_, defSite_blk s1, U o o' s2 w3, Or.inl ⟨i, s1⟩⟩
          rcases s3 with s3 | s3
          · have := hc.bo; omega
          · rw [s3]; exact w1
        · have blk' : ∃ b', HoonMap.get g'.blocks o = some b' := by
            obtain ⟨b', hb', -⟩ := Fr'.par o b (by rw [b1]; exact hb); exact ⟨b', hb'⟩
          have Uo := U o o (I.id o ol) w3
          rcases mem_elsV_cons.mp hv with hw | hv
          · obtain ⟨l, hl0, hw'⟩ := tw_elEs_next.mp hw
            rcases List.mem_cons.mp hl0 with rfl | hl0
            · obtain ⟨en, hen, hz, hr⟩ := hw'
              obtain ⟨o', hF, ⟨b', hb', hp⟩, hρ⟩ := PT en hen df hr
              exact Or.inl ⟨o', by have := hc.bo; omega, ⟨b', hb'⟩, U o o' (hρ.trans hz) w3,
                Or.inl ⟨Option.none, b', hb', hp⟩⟩
            · exact Or.inl ⟨o, w1, blk', Uo, Or.inr ⟨hvr, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr
                (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl0, hw'⟩))))))⟩⟩
          · exact Or.inl ⟨o, w1, blk', Uo, Or.inr ⟨hvr, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr
              (mem_elsV_cons.mpr (Or.inr hv)))))⟩⟩
      · exact Or.inr ⟨w1, horph df ⟨by have := w2.1; omega, by rw [b1]; exact w2.2.1, w2.2.2⟩⟩
    · have hdf : df = rc := h
      subst hdf
      exact Or.inr ⟨hre, horph df ⟨by omega, by rw [b1]; exact hnd, fun z => ⟨hnt z, hnq⟩⟩⟩

/-- **The potential says the next register is fresh** (a general tool), at a measure that counts the definitions
(`keyDK`: `Nat.le_add_right _ _`; `addD` of one that does): `re` itself is defined in no block and is not among
the registers held. -/
theorem gxd_fresh {D : Comp.Gen Map → Nat → Nat} {g : Comp.Gen Map} {l : List Nat} (hD : defD g g.re ≤ D g g.re)
    (h : GXD D g l) : ¬ Defd g.blocks g.re ∧ g.re ∉ l := by
  have := h g.re
  rw [if_pos (Nat.le_refl _)] at this
  exact ⟨defD_zero.mp (by omega), fun hm => by have := List.count_pos_iff.mpr hm; omega⟩

/-- **`condFam_fork` from the potential before `re`** (track CF1): at a measure that counts the definitions (the
floor `keyDK`), over a list `L` that holds the req registers and the registers of every tree of the stack, the
potential of the state before `re` gives the three hypotheses on `rc` (`gxd_fresh`).  What is left beyond the field
is `g0.re ≤ s0.g.re` and that potential. -/
theorem condFam_fork_gxd (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map)
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) s0)
    (e0 : liftS (re : CM Map Nat) s0 = some (rc, s)) (hl : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s'))
    (hre : g0.re ≤ s0.g.re) {D : Comp.Gen Map → Nat → Nat} {L : List Nat}
    (hD : defD s0.g s0.g.re ≤ D s0.g s0.g.re) (gx0 : GXD D s0.g L)
    (hq : ∀ y ∈ reqPot s0.soft, y ∈ L) (ht : ∀ z, ∀ y ∈ elsV ((nex.goal, R, γ) :: Gs) z, y ∈ L) :
    CondFam g0 rid laz0 ((x.1.goal, [], γ) :: (x.2.goal, [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) nex.th, R, pdG (some condPd) γ rc) :: Gs) s' := by
  have hrc : s0.g.re = rc := (Prod.mk.inj (Option.some.inj (liftS_run e0).1)).1
  subst hrc
  obtain ⟨h1, h2⟩ := gxd_fresh hD gx0
  exact condFam_fork nex _ R γ Gs s0 s x s' hc e0 hl e hre h1 (fun z hm => h2 (ht z _ hm)) (fun hm => h2 (hq _ hm))

end Field

#check @defSite_blk
#check @FkI
#check @TP
#check @FkI.lift
#check @forkL_fkI
#check @condFam_fork
#check @gxd_fresh
#check @condFam_fork_gxd

#print axioms forkL_fkI
#print axioms condFam_fork
#print axioms condFam_fork_gxd

end Raw
end SkaModel
end Formalization
