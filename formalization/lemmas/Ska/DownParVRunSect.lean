import lemmas.Ska.DownParTreeJoin
import lemmas.Ska.DownParVRunAsk
import lemmas.Ska.DownParVSect

/-!
# `+sect` at `DI` (track C9i)

`kuStepsGS_of`'s `hsect`: `+sect` emits the two hops where the branches begin (`o0b` to branch 0's start,
`o1b` to branch 1's), tags them, and (`sectThread`) gives the join `t` (the target of the end `o0end`'s
hop) a parameter for each proxy a branch made that is read outside the branches' region, passed by the
two ends.  The hops and the `%pick` goal of the two fresh labels are `di_hopJoin` (track C10b), the tags
are quiet, and the threading keeps `DI` from what it reads of the run:

* `SectFacts` (what the ghost clause must give at `+sect`): the ends are two old labels, and where `o0end`
  hops to `t`: the cond fact `SectCondOK` (C2) at the stack's virtual parameters, `t` neither end, only
  the two ends jump to `t` (`JIn`), `t` is neither branch's start, and no goal below the branches targets
  `t`.
* **`di_sectThread`**: the threading keeps `DI` (`downParV_sectThread`, now also with the arguments, the
  paths and the parameters off the join; `rg_sectThread`; `sectThread_parNodup`; `jfit_parMap`);
* `tw_sectPick`: the `%pick` element's tree off its two targets is the three replaced elements';
* **`di_sect`**: `hsect` at `DI` from `SectFacts` at the state `+sect` starts from.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `JFit` is kept where `bo` grows and the target keeps its parameters (or its lack of a block). -/
theorem jfit_parMap {g g' : Comp.Gen Map} {j : Jmp} (h : JFit g j) (hbo : g.bo ≤ g'.bo)
    (hp : (HoonMap.get g'.blocks j.there).map Blob.par = (HoonMap.get g.blocks j.there).map Blob.par) :
    JFit g' j := by
  obtain ⟨j1, j2, j3, j4⟩ := h
  refine ⟨j1, Nat.lt_of_lt_of_le j2 hbo, fun b hb => ?_, fun hb => ?_⟩
  · rw [hb] at hp
    cases e : HoonMap.get g.blocks j.there with
    | none => rw [e] at hp; simp at hp
    | some b0 => rw [e] at hp; simp only [Option.map_some, Option.some.injEq] at hp; rw [hp]; exact j3 b0 e
  · rw [hb] at hp
    cases e : HoonMap.get g.blocks j.there with
    | none => exact j4 e
    | some b0 => rw [e] at hp; simp at hp

/-- **`+sect`'s threading keeps `DI`** (track C9i) at a stack none of whose goals targets the join, from
the cond fact at the join (`SectCondOK`), the ends distinct and apart from the join, and only the two ends
jumping to the join. -/
theorem di_sectThread {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {rid o0end o1end : Nat}
    {cb cw : Map (Nat × List Nat)} {u : Unit} {g' : Comp.Gen Map} (D : DI Gs s) (hne : o0end ≠ o1end)
    (hc : ∀ b0 t0, HoonMap.get s.g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK s.g (fun z => softV s.soft z ++ elsV Gs z) rid t0.there cb cw ∧ o0end ≠ t0.there ∧
      o1end ≠ t0.there ∧ JIn t0.there (fun k _ => k = o0end ∨ k = o1end) s.g.blocks ∧
      ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t ≠ t0.there)
    (e : (sectThread rid o0end o1end cb cw : CM Map Unit) s.g = some (u, g')) : DI Gs ⟨g', s.soft⟩ := by
  obtain ⟨Hd, Ha, Hre, Hfw, Hpar⟩ := downParV_sectThread D.dpv D.arg
    (fun b0 t0 hb hf => ⟨(hc b0 t0 hb hf).1, (hc b0 t0 hb hf).2.1, (hc b0 t0 hb hf).2.2.1, hne⟩) e
  obtain ⟨R', bo', -, tgt, b0, t0, hb0, hf0, -, -, -⟩ :=
    rg_sectThread D.rg hne (fun b0 t0 hb hf => (hc b0 t0 hb hf).2.2.2.1) e
  have hT := (hc b0 t0 hb0 hf0).2.2.2.2
  have hj : ∀ e ∈ Gs, ∀ j : Jmp, j.there ∈ gTgts e.1 → JFit s.g j → JFit g' j := fun e he j hm hf =>
    jfit_parMap hf (Nat.le_of_eq bo'.symm) (Hpar b0 t0 hb0 hf0 _ (hT e he _ hm))
  exact {
    dpv := Hd
    rg := R'
    ab := sectThread_parNodup D.ab e
    arg := fun y b j r hb hjm hr => Nat.lt_of_lt_of_le (Ha y b j r hb hjm hr) Hre
    vlt := fun z q hq => Nat.lt_of_lt_of_le (D.vlt z q hq) Hre
    vbo := fun z q hz => D.vbo z q (by rw [← bo']; exact hz)
    fit := fun e he laz th hg => hj e he th (by rw [hg]; simp [gTgts]) (D.fit e he laz th hg)
    key := D.key.pres (rpres_ofThere Hfw)
    el := fun e he => ⟨fun y n hp => ⟨hj e he y (by rw [hp]; simp [gTgts]) ((D.el e he).1 y n hp).1,
      hj e he n (by rw [hp]; simp [gTgts]) ((D.el e he).1 y n hp).2⟩, (D.el e he).2⟩ }

/-- **The `%pick` element of `+sect` adds no tree off its two targets**: a register of its tree at a label
other than `y` and `n` is one of the three replaced elements', at the same label. -/
theorem tw_sectPick {Γ : Type} {y n : Nat} {l0 l1 : Lazy S} {th0 th1 : Jmp} {G : CGoalL S} {γ0 γ1 γ : Γ}
    {R : List (Lazy S)} {z q : Nat}
    (hw : TW (elEs ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) : GEl S Γ)) z q)
    (hy : z ≠ y) (hn : z ≠ n) :
    ∃ e ∈ ([(CGoalL.next l0 th0, [], γ0), (CGoalL.next l1 th1, [], γ1), (G, R, γ)] : List (GEl S Γ)),
      TW (elEs e) z q := by
  obtain ⟨p, hpm, hz, hq⟩ := hw
  simp only [elEs, gTree, List.nil_append, List.mem_flatMap] at hpm
  obtain ⟨r, hr, hpr⟩ := hpm
  simp only [riderEs, List.mem_append] at hpr
  rcases List.mem_cons.mp hr with rfl | hr
  · rcases hpr with hpt | hpe
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpt
      simp only [gTgts, jmp0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact absurd hz.symm hy
      · exact absurd hz.symm hn
    · simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_append,
        List.mem_cons] at hpe
      rcases hpe with (rfl | hpe) | (rfl | hpe)
      · exact absurd hz.symm hy
      · exact ⟨_, List.mem_cons_self .., ⟨p, by simp [elEs, gTree, treeEs, hpe], hz, hq⟩⟩
      · exact absurd hz.symm hn
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ⟨p, by simp [elEs, gTree, treeEs, hpe], hz, hq⟩⟩
  · rcases hpr with hpt | hpe
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpt
      simp only [gTgts, jmp0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact absurd hz.symm hy
      · exact absurd hz.symm hn
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        tw_riderEntries hr ⟨p, hpe, hz, hq⟩⟩

/-- **What `+sect` reads of the run** (track C9i; open: the ghost clause of the branches must give it), at
the state `s` it starts from, with `Gs0` the stack there and `Gs` the stack below the branches and the
fork's tree-less goal: the two ends are distinct old labels, and where the end `o0end` hops to the join
`t0`: the cond fact `SectCondOK` at the stack's virtual parameters (C2), `t0` is neither end, only the two
ends jump to `t0`, `t0` is neither branch's start, and no goal of `Gs` targets `t0`. -/
def SectFacts {Γ : Type} (s : GenSf Map) (Gs0 Gs : List (GEl S Γ)) (nex0 nex1 : NextL S) (o0end o1end : Nat)
    (rb : List Nat) (cb cw : Map (Nat × List Nat)) : Prop :=
  o0end < s.g.bo ∧ o1end < s.g.bo ∧ o0end ≠ o1end ∧
  ∀ rid b0 t0, rb.head? = some rid → HoonMap.get s.g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
    SectCondOK s.g (fun z => softV s.soft z ++ elsV Gs0 z) rid t0.there cb cw ∧ o0end ≠ t0.there ∧
    o1end ≠ t0.there ∧ JIn t0.there (fun k _ => k = o0end ∨ k = o1end) s.g.blocks ∧
    t0.there ≠ nex0.th.there ∧ t0.there ≠ nex1.th.there ∧ ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t ≠ t0.there

theorem liftS_emit (b : Blob) (s : GenSf Map) :
    liftS (emit b : CM Map Nat) s = some (s.g.bo, ⟨s.g.emitted b, s.soft⟩) := by
  unfold liftS; rw [emit_apply]; rfl

/-- **`hsect` of `kuStepsGS_of` at `DI`, from `SectFacts`** (track C9i): the two hops and the `%pick` goal
(`di_hopJoin`), the two tags (quiet), then the threading (`di_sectThread`) at the new stack, whose facts
are those at the start: the new blocks are fresh labels that hop to the branches' starts (not the join), so
the join reaches only old labels, where the new stack's trees are the old one's (`tw_sectPick`). -/
theorem di_sect {Γ : Type} (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat))
    (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s'
    (hF : SectFacts s ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs)
      Gs nex0 nex1 o0 o1 rb cb cw)
    (e : liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (x, s'))
    (D : DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s) :
    DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' := by
  obtain ⟨ho0, ho1, hne, hF⟩ := hF
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hd : s.g.drop = false := D.rg.drop
  cases rb with
  | nil => cases e'
  | cons rid rest =>
  unfold sect at e'
  obtain ⟨o0b, g1, h1, e'⟩ := st_bind e'
  obtain ⟨o1b, g2, h2, e'⟩ := st_bind e'
  obtain ⟨u1, g3, h3, e'⟩ := st_bind e'
  obtain ⟨u2, g4, h4, e'⟩ := st_bind e'
  obtain ⟨g5, G, h5, e'⟩ := st_bind e'
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, hg1⟩ := h1
  obtain ⟨rfl, hg2⟩ := h2
  rw [setTag_apply, Option.some.injEq, Prod.mk.injEq] at h3 h4
  obtain ⟨-, hg3⟩ := h3
  obtain ⟨-, hg4⟩ := h4
  rw [get_apply, Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  have bo1 : g1.bo = s.g.bo + 1 := by rw [← hg1]; rfl
  have GB : g4.blocks = HoonMap.put (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop nex0.th⟩) (s.g.bo + 1)
      ⟨[], [], Termin.hop nex1.th⟩ := by
    rw [← hg4, ← hg3, tagged_blocks, tagged_blocks, ← hg2, ← hg1]; simp [Gen.emitted, hd]
  have Gre : g4.re = s.g.re := by rw [← hg4, ← hg3, tagged_re, tagged_re, ← hg2, ← hg1]; rfl
  have Gcond : g4.cond = s.g.cond := by rw [← hg4, ← hg3, tagged_cond, tagged_cond, ← hg2, ← hg1]; rfl
  have Gd : g4.drop = false := by rw [← hg4, ← hg3, tagged_drop, tagged_drop, ← hg2, ← hg1]; exact hd
  rw [Gd] at e'
  simp only [Bool.false_eq_true, if_false] at e'
  obtain ⟨u3, g6, h6, e'⟩ := st_bind e'
  obtain ⟨a0, a1, h7, hx⟩ := ifs_some e'
  simp only at h7 hx
  subst h7; subst hx
  -- the two hops and the `%pick` goal
  have D2 := di_hopJoin ⟨[], [], Termin.hop nex0.th⟩ ⟨[], [], Termin.hop nex1.th⟩ nex0.laz nex1.laz nex0.th nex1.th
    (CGoalL.next (ofSure Sure.bunt) th) γ0 γ1 R γ Gs rfl
    (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact a0) rfl rfl
    (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; exact a1) rfl s s.g.bo ⟨g1, s.soft⟩ g1.bo
    ⟨g2, s.soft⟩ (by rw [liftS_emit, hg1]) (by rw [liftS_emit, ← hg2]) D
  -- the two tags
  have D3 := D2.quiet (g' := g3) ((QM.setTag' s.g.bo (rid :: rest)).q g2 () g3 (by rw [setTag_apply, hg3]))
    (Nat.le_of_eq (by rw [← hg3, tagged_re]))
  have D4 := D3.quiet (g' := g4) ((QM.setTag' g1.bo (rid :: rest)).q g3 () g4 (by rw [setTag_apply, hg4]))
    (Nat.le_of_eq (by rw [← hg4, tagged_re]))
  -- the threading, from the facts at the start
  refine di_sectThread (s := ⟨g4, s.soft⟩) D4 hne (fun b0 t0 hb hf => ?_) h6
  dsimp only at hb ⊢
  have Gget : ∀ k, k < s.g.bo → HoonMap.get g4.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [GB, HoonMap.get_put, HoonMap.get_put, if_neg (by omega), if_neg (by omega)]
  have hb' : HoonMap.get s.g.blocks o0 = some b0 := by rw [← Gget _ ho0]; exact hb
  obtain ⟨hco, n0, n1, hJI, tn0, tn1, hTG⟩ := hF rid b0 t0 rfl hb' hf
  have hJ : JmpLt s.g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  have ht : t0.there < s.g.bo := hJ _ _ t0 hb' (by simp [getJmps, hf])
  have sG : ∀ x, x < s.g.bo → SameAt x s.g.blocks g4.blocks := fun x hx => sameAt_of_get (Gget x hx)
  have hnG : ∀ y b j, HoonMap.get s.g.blocks y = some b → j ∈ getJmps b.fin → SameAt j.there s.g.blocks g4.blocks :=
    fun y b j hb hj' => sG _ (hJ y b j hb hj')
  refine ⟨fun k df tag hk htg => ?_, n0, n1, fun k b hb j hj et => ?_, fun e he t hm => ?_⟩
  · rw [Gcond] at hk
    obtain ⟨l, sv⟩ := hco k df tag hk htg
    refine ⟨by rw [Gre]; exact l, fun z hz => ?_⟩
    obtain ⟨hz0, hsz⟩ := rfrom_sameAt hnG _ _ hz (sG _ ht)
    have zlt : z < s.g.bo := rfrom_lt hJ hz0 ht
    obtain ⟨s1, s2⟩ := sv z hz0
    refine ⟨fun hm => ?_, fun bz hbz => ?_⟩
    · rcases List.mem_append.mp hm with h | h
      · exact s1 (List.mem_append_left _ h)
      · obtain ⟨e, he, hw⟩ := mem_elsV.mp h
        rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨e', he', hw'⟩ := tw_sectPick (th0 := nex0.th) (th1 := nex1.th)
            (G := CGoalL.next (ofSure Sure.bunt) th) (γ0 := γ0) (γ1 := γ1) hw (Nat.ne_of_lt zlt) (by omega)
          exact s1 (List.mem_append_right _ (mem_elsV.mpr ⟨e', List.mem_append_left Gs he', hw'⟩))
        · exact s1 (List.mem_append_right _ (mem_elsV.mpr
            ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)), hw⟩))
    · cases hbz0 : HoonMap.get s.g.blocks z with
      | none => rw [hsz.2 hbz0] at hbz; cases hbz
      | some bz0 =>
        obtain ⟨bz1, hbz1, hp1, -⟩ := hsz.1 bz0 hbz0
        rw [hbz] at hbz1; cases hbz1
        rw [hp1]; exact s2 bz0 hbz0
  · rw [GB, HoonMap.get_put, HoonMap.get_put] at hb
    split at hb
    · cases hb; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact absurd et.symm tn1
    split at hb
    · cases hb; simp only [finJumps, List.mem_singleton] at hj; subst hj; exact absurd et.symm tn0
    · exact hJI k b hb j hj et
  · rcases List.mem_cons.mp he with rfl | he
    · simp only [gTgts, jmp0, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> omega
    · exact hTG e he t hm

/-! ## `SectFacts` from the arm's run (track C9j) -/

/-- **The soft clause at a `%6` arm's start** (track C9j): the soft map's clause (`SoftI`), and every label of the
goal's tree is at least `1` and no `plain` / `last` of an entry: the parts of `RunPre` that `DI` does not carry. -/
def SoftAt (laz : Lazy S) (s0 : GenSf Map) : Prop :=
  SoftI s0.g s0.soft ∧ ∀ x ∈ Labs (entries laz), 1 ≤ x ∧ ¬ PL s0.soft x

/-- **The branch runs of a `%6` arm meet their post** (track U5): `RunOK` of every run of the kind `Rk`
(`runOKK_runLCS2` on the n-ary side; the whole-subject run lifted, `runOKK_runKH` in `Ska/UnaryRunDI.lean`). -/
def RunOKK (Rk : SixRunK S Map) : Prop :=
  ∀ env snd sup q, RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) (Rk env snd sup q)

theorem runOKK_runLCS2 : RunOKK (S := S) (Map := Map) runLCS2 := fun env snd sup q => runOK_runLCS2 env snd q sup

/-- **What the fork step and the branch runs leave for `+sect`, from the arm's run** (track C9j): `rg_sixFork` /
`rg_sixSimple` at the run's equations (`SixHist`), the branch posts by `runOK_runLCS2`.  Track C9k: also the
branch runs' states and equations (for run facts of the branch runs, `diSectCond_of`).  Track U5: at every run
kind `Rk` whose runs meet their post (`hR`, by default `runOKK_runLCS2`).  Track C9t: branch 0's start count (`LL`, `GXl`,
from `SixHist`), for U's `BodyKeepAt`.  Track C9v: branch 1's start count too (for `RunCondAt`).  Track CU2: at a
history with a fact `B` of the two branch starts (CU1's `BrSel`), which holds at the states returned (the last
conjunct; `diSectCond_at` reads `DI` there). -/
theorem sixJoin_of_hist {Rk : SixRunK S Map} {laz : Lazy S} {th : Jmp} {s0 s s' : GenSf Map} {l0 l1 : Lazy S}
    {th0 th1 : Jmp} {nex0 nex1 : NextL S} {rb : List Nat} {cb cw : Map (Nat × List Nat)} {x : Lazy S × Nat × Nat}
    {B : Option (GenSf Map → GenSf Map → Prop)}
    (H : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk B)
    (e : liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s'))
    (h : RG s0.g) (pre : RunPre (CGoalL.next laz th) s0.g s0.soft) (hR : RunOKK Rk := by exact runOKK_runLCS2) :
    th0 = jmp0 s0.g.bo ∧ th1 = jmp0 (s0.g.bo + 1) ∧
      ∃ (s3 s4 : GenSf Map) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q r : Nomm),
        s3.soft = s0.soft ∧ s3.g.cond = cb ∧ s4.g.cond = cw ∧
        Rk env snd sup r (CGoalL.next l1 th1) rb s3 = some (nex1, s4) ∧
        Rk env snd sup q (CGoalL.next l0 th0) rb s4 = some (nex0, s) ∧ (LL l0 s4.g ∧ GXl s4.g.re (sarR l0)) ∧
        (LL l1 s3.g ∧ GXl s3.g.re (sarR l1)) ∧
        SixJoin s0.g s3.g s4.g s.g l0 l1 nex0 nex1 s0.soft s4.soft s.soft ∧ ∀ b, B = some b → b s3 s4 := by
  obtain ⟨-, -, s2, s3, s4, rid, env, snd, sup, q, r, H⟩ := H
  obtain ⟨⟨hf, e2, -, c3, e4, c4, e6, k0a, k0b, k1⟩, hB⟩ :
      (SixFork laz th s0 l0 l1 th0 th1 s2 ∧ liftS (idM : CM Map Nat) s2 = some (rid, s3) ∧ rb.head? = some rid ∧
        s3.g.cond = cb ∧ Rk env snd sup r (CGoalL.next l1 th1) rb s3 = some (nex1, s4) ∧ s4.g.cond = cw ∧
        Rk env snd sup q (CGoalL.next l0 th0) rb s4 = some (nex0, s) ∧ LL l0 s4.g ∧ GXl s4.g.re (sarR l0) ∧
        LL l1 s3.g ∧ GXl s3.g.re (sarR l1)) ∧ ∀ b, B = some b → b s3 s4 := by
    cases B with
    | none => exact ⟨H, fun b hb => by cases hb⟩
    | some b0 => exact ⟨H.1, fun b hb => by cases hb; exact H.2⟩
  have H0 := (hR env snd sup q).at e6 rfl
  rcases hf with ⟨rc, s1, e0, e1⟩ | ⟨o0, o1, sp, ef, rfl, rfl, rfl, rfl⟩
  · have hs3 : s3.soft = s0.soft := by rw [(liftS_run e2).2, (liftS_run e1).2, (liftS_run e0).2]
    have H1 := (hR env snd sup r).at e4 hs3
    obtain ⟨-, p1, p2, J⟩ := rg_sixFork h pre (liftS_run e0).1 (liftS_run e1).1 (liftS_run e2).1 H1 H0 (liftS_run e).1
    exact ⟨p1, p2, s3, s4, env, snd, sup, q, r, hs3, c3, c4, e4, e6, ⟨k0a, k0b⟩, k1, J, hB⟩
  · unfold forkSureO at ef
    obtain ⟨a0, t1, f1, ef⟩ := sbind_some ef
    obtain ⟨a1, t2, f2, ef⟩ := sbind_some ef
    obtain ⟨sp', t3, f3, ef⟩ := sbind_some ef
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at ef
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := ef
    have hs3 : s3.soft = s0.soft := by rw [(liftS_run e2).2, (liftS_run f3).2, (liftS_run f2).2, (liftS_run f1).2]
    have H1 := (hR env snd sup r).at e4 hs3
    obtain ⟨-, h0, h1, J⟩ := rg_sixSimple h pre (liftS_run f1).1 (liftS_run f2).1 (liftS_run f3).1 (liftS_run e2).1
      H1 H0 (liftS_run e).1
    subst h0 h1
    exact ⟨rfl, rfl, s3, s4, env, snd, sup, q, r, hs3, c3, c4, e4, e6, ⟨k0a, k0b⟩, k1, J, hB⟩

/-- Every target of a stack at `DI` is below `bo` (track C9j). -/
theorem di_tgtsLt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DI Gs s) :
    ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < s.g.bo := by
  rintro ⟨G, R, γ⟩ he t ht
  cases G with
  | next laz th =>
    simp only [gTgts, List.mem_singleton] at ht
    subst ht
    exact (D.fit _ he laz th rfl).2.1
  | pick y n =>
    simp only [gTgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨hy, hn⟩ := (D.el _ he).1 y n rfl
    rcases ht with rfl | rfl
    · exact hy.2.1
    · exact hn.2.1
  | done => simp [gTgts] at ht

/-- **`RunPre` at a `%6` arm's start** (track C9k, out of `sectFacts_of_hist`): from `DI`, the soft clause there
(`SoftAt`), the goal's jump passing nothing and its tree's labels below `bo`. -/
theorem runPre_of_softAt {Γ : Type} {laz : Lazy S} {th : Jmp} {s0 : GenSf Map} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} (D0 : DI ((CGoalL.next laz th, R, γ) :: Gs) s0) (hs : SoftAt laz s0) (hth : NoA th)
    (hll : LL laz s0.g) : RunPre (CGoalL.next laz th) s0.g s0.soft :=
  ⟨⟨D0.fit _ (List.mem_cons_self ..) laz th rfl, Or.inl rfl⟩, fun _ _ h => by cases h; exact hth,
    fun y hy => by
      have hy' : y ∈ Labs (entries laz) := hy
      refine ⟨(hs.2 y hy').1, ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      exact hll.2 z hz, hs.1,
    fun y hp hy => (hs.2 y hy).2 hp⟩

/-- **`SectFacts` from the arm's run** (track C9j), all but the cond fact (`hc`): at `DI` and the soft clause at
the arm's start `s0` (`RunPre` there), the arm's run since (`SixHist`) gives the ends `s0.bo`, `s0.bo + 1` and
the join's facts (`sixJoin_of_hist`); no goal below the branches targets the join, as every target at `s0` is
below `s0.bo` (`di_tgtsLt`) and the join is new from `s0.bo + 2` on.  Track U5: at every run kind `Rk` whose runs meet their post. -/
theorem sectFacts_of_hist {Γ : Type} {Rk : SixRunK S Map} {laz : Lazy S} {th : Jmp} {s0 s s' : GenSf Map}
    {l0 l1 : Lazy S} {th0 th1 : Jmp}
    {nex0 nex1 : NextL S} {rb : List Nat} {cb cw : Map (Nat × List Nat)} {x : Lazy S × Nat × Nat} {R : List (Lazy S)}
    {γ : Γ} {Gs0 Gs : List (GEl S Γ)}
    (D0 : DI ((CGoalL.next laz th, R, γ) :: Gs) s0) (hs : SoftAt laz s0)
    (H : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk)
    (e : liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s'))
    (hc : ∀ rid b0 t0, rb.head? = some rid → HoonMap.get s.g.blocks th0.there = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK s.g (fun z => softV s.soft z ++ elsV Gs0 z) rid t0.there cb cw)
    (hR : RunOKK Rk := by exact runOKK_runLCS2) :
    SectFacts s Gs0 Gs nex0 nex1 th0.there th1.there rb cb cw := by
  have pre := runPre_of_softAt D0 hs H.1 H.2.1
  obtain ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, J, -⟩ := sixJoin_of_hist H e D0.rg pre hR
  have T := di_tgtsLt D0
  have hl := J.lt
  unfold SectFacts
  refine ⟨by show s0.g.bo < s.g.bo; omega, by show s0.g.bo + 1 < s.g.bo; omega,
    by show s0.g.bo ≠ s0.g.bo + 1; omega, fun rid b0 t0 hr hb hf => ?_⟩
  obtain ⟨j1, j2, j3, j4⟩ := J.join b0 t0 hb hf
  refine ⟨hc rid b0 t0 hr hb hf, by show s0.g.bo ≠ t0.there; omega, by show s0.g.bo + 1 ≠ t0.there; omega, j4, j2, j3,
    fun e he t ht => ?_⟩
  have := T e (List.mem_cons_of_mem _ he) t ht
  omega

#check @jfit_parMap
#check @di_sectThread
#check @tw_sectPick
#check @SectFacts
#check @liftS_emit
#check @di_sect
#print axioms di_sect
#check @SoftAt
#check @sixJoin_of_hist
#check @di_tgtsLt
#check @runPre_of_softAt
#check @sectFacts_of_hist
#print axioms sectFacts_of_hist

end Raw
end SkaModel
end Formalization
