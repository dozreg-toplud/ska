import lemmas.Fin.FinShapeWalk

/-!
# The walk of `+run-shape` against `+run` at `%6` (track FIN, run thirteen, task 3)

The case `%6` of the law of the walk `WalkAt` (`FinShapeWalk.lean`).

* The branches: the no branch is run first, then the yes branch, each from the goal of the fork (`+fork-sure`
  gives each branch its own registers of the same shape: `fork_rel`), then `+sect` makes the two blocks where the
  branches begin and the need of the fork (`+side` on the entries of both), then the condition is run for
  `%pick` of the two blocks, then `+copy`.  **`walk_fork`** is that composition from the laws of the three runs.
  While the no branch runs, the jumps of the goal of the yes branch are held as entries of no soft label, so
  that they are no soft labels after (the frame of the walk over the entries alive).
* The renaming grows by the two blocks of `+sect` and by the fork itself (`Rens.addSect`, `StI.addSect`).
* Under `%next` with entries that need something the goal is first met by `+lerf` (`lerf_rel_blocks`, frame
  `lerfS_frm`), or, where `+lerf` answers `~`, by `+kerf` (`kerfS_frm`): **`walk_sixSimple`** is the rest.
* **`walk_n6`**: the case, from the law at the three sub-nomms.
* `walk_n2_ind`: the case `%2` at an indirect call (no call information).
* **`walkAt_all`**, **`simSum_of_births`**: the law at every nomm, and `SimSum T` on the environments of the
  driver, from the two cases that are NOT proved: the direct call (`Nomm.n2 p q (some (b, k))`) and `%mean`,
  where the entry of a soft call is born.

Every theorem depends on `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## Small steps of `+sect` and of the prologue of the fork -/

theorem oo_inv {g g' : Gen TM} {o : Nat} (h : oo g = some (o, g')) : o = g.bo ∧ g'.bo = g.bo + 1 := by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen TM)) = some (o, g') := h
  cases h'
  exact ⟨rfl, rfl⟩

theorem idM_inv {g g' : Gen TM} {i : Nat} (h : idM g = some (i, g')) : g'.bo = g.bo := by
  have h' : some (g.id, ({ g with id := g.id + 1 } : Gen TM)) = some (i, g') := h
  cases h'
  rfl

theorem getCond_inv {g g' : Gen TM} {c : TM (Nat × List Nat)} (h : getCond g = some (c, g')) : g' = g := by
  have h' : some (g.cond, g) = some (c, g') := h
  cases h'
  rfl

theorem jabBlock_bo (o : Nat) (f : Blob → Option Blob) : BoM (jabBlock o f : CM TM Unit) := fun g u g' e => by
  unfold jabBlock at e
  cases hb : HoonMap.get g.blocks o with
  | none => rw [hb] at e; cases e
  | some b =>
    rw [hb] at e
    simp only [Option.bind_some] at e
    obtain ⟨b', _, e'⟩ := Option.map_eq_some_iff.1 e
    cases e'
    exact Nat.le_refl _

theorem sectStep_bo (rid : Nat) (yes : Bool) (made : TM (Nat × List Nat)) (acc : SectAcc TM) (k : Nat) :
    BoM (sectStep rid yes made acc k : CM TM (SectAcc TM)) := fun g a g' e => by
  unfold sectStep at e
  repeat' split at e
  all_goals first
    | (cases e; exact Nat.le_refl _)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at e
       obtain ⟨_, e2⟩ := e
       rw [← e2]
       exact Nat.le_refl _)

theorem foldlM_bo {α β : Type} (f : β → α → CM TM β) (hf : ∀ b a, BoM (f b a)) :
    ∀ (l : List α) (b : β), BoM (l.foldlM f b)
  | [], b => by rw [List.foldlM_nil]; exact BoM.pure _
  | a :: l, b => by rw [List.foldlM_cons]; exact BoM.bind (hf b a) fun b' => foldlM_bo f hf l b'

theorem sectThread_bo (rid o0e o1e : Nat) (cB cW : TM (Nat × List Nat)) :
    BoM (sectThread rid o0e o1e cB cW : CM TM Unit) := fun g u g' h => by
  unfold sectThread at h
  cases e0 : HoonMap.get g.blocks o0e with
  | none => rw [e0] at h; cases h
  | some b0 =>
    cases e1 : HoonMap.get g.blocks o1e with
    | none => rw [e0, e1] at h; cases h
    | some b1 =>
      rw [e0, e1] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i t0 t1 f0 f1
        by_cases ht : t0.there ≠ t1.there
        · rw [if_pos ht] at h; cases h
        rw [if_neg ht] at h
        cases ebt : HoonMap.get g.blocks t0.there with
        | none => rw [ebt] at h; cases h
        | some bt =>
          rw [ebt] at h
          simp only [Option.bind_some] at h
          obtain ⟨acc1, g1, a1, h⟩ := bindC_some h
          obtain ⟨acc2, g2, a2, h⟩ := bindC_some h
          obtain ⟨u1, g3, j1, h⟩ := bindC_some h
          obtain ⟨u2, g4, j2, h⟩ := bindC_some h
          have b1' := foldlM_bo _ (fun b a => sectStep_bo rid true _ b a) _ _ _ _ _ a1
          have b2' := foldlM_bo _ (fun b a => sectStep_bo rid false _ b a) _ _ _ _ _ a2
          have b3' := jabBlock_bo _ _ _ _ _ j1
          have b4' := jabBlock_bo _ _ _ _ _ j2
          have b5' := jabBlock_bo _ _ _ _ _ h
          omega
      · cases h

/-- **What `+sect` makes**: the two blocks are the next two, and the need of the fork is `+side` of the two
needs. -/
theorem sect_inv {nex0 nex1 : NextL LS} {o0e o1e : Nat} {rb : List Nat} {cB cW : TM (Nat × List Nat)}
    {g g' : Gen TM} {res : Lazy LS × Nat × Nat} (hrun : sect nex0 nex1 o0e o1e rb cB cW g = some (res, g')) :
    res = ((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++ Lazy.side g.bo false (g.bo + 1) nex1.laz⟩ :
      Lazy LS), g.bo, g.bo + 1) ∧ g.bo + 2 ≤ g'.bo := by
  cases rb with
  | nil =>
    have hrun' : (Option.none : Option ((Lazy LS × Nat × Nat) × Gen TM)) = some (res, g') := hrun
    cases hrun'
  | cons rid rest =>
    simp only [sect] at hrun
    obtain ⟨o0b, g1, e1, hrun⟩ := bindC_some hrun
    obtain ⟨o1b, g2, e2, hrun⟩ := bindC_some hrun
    obtain ⟨u3, g3, e3, hrun⟩ := bindC_some hrun
    obtain ⟨u4, g4, e4, hrun⟩ := bindC_some hrun
    obtain ⟨gg, g5, e5, hrun⟩ := bindC_some hrun
    obtain ⟨rfl, hb1⟩ := emit_inv e1
    obtain ⟨rfl, hb2⟩ := emit_inv e2
    have hb3 := setTag_inv e3
    have hb4 := setTag_inv e4
    have e5' : some (g4, g4) = some (gg, g5) := e5
    cases e5'
    have tail : ∀ (gX : Gen TM), ((if nex0.th.args ≠ [] then (fun _ => Option.none)
        else if nex1.th.args ≠ [] then (fun _ => Option.none)
        else pure ((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++ Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS),
          g.bo, g1.bo)) : CM TM (Lazy LS × Nat × Nat)) gX = some (res, g') →
        res = ((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++ Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS),
          g.bo, g1.bo) ∧ gX.bo ≤ g'.bo := fun gX h => by
      by_cases a0 : nex0.th.args ≠ []
      · rw [if_pos a0] at h
        have h' : (Option.none : Option ((Lazy LS × Nat × Nat) × Gen TM)) = some (res, g') := h
        cases h'
      · rw [if_neg a0] at h
        by_cases a1 : nex1.th.args ≠ []
        · rw [if_pos a1] at h
          have h' : (Option.none : Option ((Lazy LS × Nat × Nat) × Gen TM)) = some (res, g') := h
          cases h'
        · rw [if_neg a1] at h
          have h' : some (((⟨Sure.bunt, Lazy.side g.bo true g.bo nex0.laz ++
              Lazy.side g.bo false g1.bo nex1.laz⟩ : Lazy LS), g.bo, g1.bo), gX) = some (res, g') := h
          cases h'
          exact ⟨rfl, Nat.le_refl _⟩
    by_cases hd : g4.drop = true
    · rw [if_pos hd] at hrun
      obtain ⟨hr, hb⟩ := tail _ hrun
      rw [hb1] at hr
      exact ⟨hr, by omega⟩
    · rw [if_neg hd] at hrun
      obtain ⟨u6, g6, e6, hrun⟩ := bindC_some hrun
      obtain ⟨hr, hb⟩ := tail _ hrun
      have hb6 := sectThread_bo _ _ _ _ _ _ _ _ e6
      rw [hb1] at hr
      exact ⟨hr, by omega⟩

/-! ## `+side` on the labels -/

theorem side_count (f : Nat) (y : Bool) (o : Nat) (z : Lazy LS) {lb : Nat} (h : lb ≠ o) :
    ((Lazy.side f y o z).map (·.o)).count lb = (z.ents.map (·.o)).count lb := by
  have hE : ∀ x ∈ entIf o [(f, y)] z.sure, x.o = o := fun x hx => by
    unfold entIf at hx
    split at hx
    · exact absurd hx List.not_mem_nil
    · rw [List.mem_singleton.1 hx]
  have e0 : ((entIf o [(f, y)] z.sure).map (·.o)).count lb = 0 :=
    List.count_eq_zero_of_not_mem (fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact h (e.symm.trans (hE x hx)))
  unfold Lazy.side
  rw [List.map_append, List.count_append, e0, Nat.zero_add, List.map_map]
  rfl

theorem side_fr {f : Nat} {y : Bool} {o : Nat} {z : Lazy LS} {n : Nat} (ho : o < n)
    (hz : ∀ e ∈ z.ents, e.o < n ∧ sureEmpty e.sure = false) :
    ∀ x ∈ Lazy.side f y o z, x.o < n ∧ sureEmpty x.sure = false := fun x hx => by
  unfold Lazy.side at hx
  rcases List.mem_append.1 hx with hx | hx
  · unfold entIf at hx
    split at hx
    · exact absurd hx List.not_mem_nil
    · rename_i hne
      rw [List.mem_singleton.1 hx]
      exact ⟨ho, by simpa using hne⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact hz b hb

/-- Entries of no soft label in front of an owned list. -/
theorem own_dums {sofp : TM SoftPart} {D K : List (LazyEnt LS)}
    (hD : ∀ y ∈ D, HoonMap.get sofp y.o = Option.none) (h : Own sofp K) : Own sofp (D ++ K) := fun lb p hs => by
  have c0 := pre_count0 hD hs
  have := h lb p hs
  rw [List.map_append, List.count_append]
  omega

/-! ## The renaming with the pairs of a fork -/

/-- The renaming with the two blocks of `+sect` and the fork they name. -/
def Rens.addSect (ρ : Rens) (i o : Nat) : Rens :=
  ⟨fun a b => ρ.mf a b ∨ (a = i ∧ b = o),
   fun a b => ρ.mo a b ∨ (a = i ∧ b = o) ∨ (a = i + 1 ∧ b = o + 1), ρ.ms⟩

theorem Rens.le_addSect (ρ : Rens) (i o : Nat) : ρ.Le (ρ.addSect i o) :=
  ⟨fun _ _ h => Or.inl h, fun _ _ h => Or.inl h, fun _ _ h => h⟩

/-- The invariant with the pairs of a fork. -/
theorem StI.addSect {ρ : Rens} {rs rs' : Comp.RSt LS} {st st' : GenSf TM} (h : StI ρ rs st)
    (hid : rs'.idg = rs.idg + 2) (hsofs : rs'.sofs = rs.sofs) (hbo : st.g.bo + 2 ≤ st'.g.bo)
    (hsofp : st'.sofp = st.sofp) (hsoft : st'.soft = st.soft := by rfl) :
    StI (ρ.addSect rs.idg st.g.bo) rs' st' := by
  refine ⟨fun l q hq => ?_, fun i hi => ?_, ⟨@fun a b b' h1 h2 => ?_, @fun a a' b h1 h2 => ?_⟩,
    ⟨@fun a b b' h1 h2 => ?_, @fun a a' b h1 h2 => ?_⟩, fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_,
    h.top.step (KsS.of_eq hsoft) (by omega)⟩
  · rw [hsofp] at hq
    have := h.lab l q hq
    omega
  · rw [hsofs]
    exact h.fresh i (by omega)
  · have h1' : ρ.mo a b ∨ (a = rs.idg ∧ b = st.g.bo) ∨ (a = rs.idg + 1 ∧ b = st.g.bo + 1) := h1
    have h2' : ρ.mo a b' ∨ (a = rs.idg ∧ b' = st.g.bo) ∨ (a = rs.idg + 1 ∧ b' = st.g.bo + 1) := h2
    rcases h1' with h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' <;>
      first
        | exact h.mo1.fn h1' h2'
        | (have := (h.mob _ _ h1').1; omega)
        | (have := (h.mob _ _ h2').1; omega)
        | omega
  · have h1' : ρ.mo a b ∨ (a = rs.idg ∧ b = st.g.bo) ∨ (a = rs.idg + 1 ∧ b = st.g.bo + 1) := h1
    have h2' : ρ.mo a' b ∨ (a' = rs.idg ∧ b = st.g.bo) ∨ (a' = rs.idg + 1 ∧ b = st.g.bo + 1) := h2
    rcases h1' with h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' <;>
      first
        | exact h.mo1.inj h1' h2'
        | (have := (h.mob _ _ h1').2; omega)
        | (have := (h.mob _ _ h2').2; omega)
        | omega
  · have h1' : ρ.mf a b ∨ (a = rs.idg ∧ b = st.g.bo) := h1
    have h2' : ρ.mf a b' ∨ (a = rs.idg ∧ b' = st.g.bo) := h2
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
      first
        | exact h.mf1.fn h1' h2'
        | (have := (h.mfb _ _ h1').1; omega)
        | (have := (h.mfb _ _ h2').1; omega)
        | omega
  · have h1' : ρ.mf a b ∨ (a = rs.idg ∧ b = st.g.bo) := h1
    have h2' : ρ.mf a' b ∨ (a' = rs.idg ∧ b = st.g.bo) := h2
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
      first
        | exact h.mf1.inj h1' h2'
        | (have := (h.mfb _ _ h1').2; omega)
        | (have := (h.mfb _ _ h2').2; omega)
        | omega
  · have hab' : ρ.mo a b ∨ (a = rs.idg ∧ b = st.g.bo) ∨ (a = rs.idg + 1 ∧ b = st.g.bo + 1) := hab
    rcases hab' with hab' | hab' | hab'
    · have := h.mob _ _ hab'; omega
    · omega
    · omega
  · have hab' : ρ.mf a b ∨ (a = rs.idg ∧ b = st.g.bo) := hab
    rcases hab' with hab' | hab'
    · have := h.mfb _ _ hab'; omega
    · omega
  · have := h.msb _ _ hab; omega

/-- **`+laze-sect` against the need that `+sect` makes**, from the related needs of the two branches. -/
theorem sect_core {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {l0 l1 : Laze LS} {z0 z1 : Lazy LS}
    {rs : Comp.RSt LS} {bo : Nat} (hR0 : RelB sofs sofp ρ l0 z0) (hR1 : RelB sofs sofp ρ l1 z1)
    (hf0 : sofsHas sofs rs.idg = false) (hf1 : sofsHas sofs (rs.idg + 1) = false)
    (hn0 : HoonMap.get sofp bo = Option.none) (hn1 : HoonMap.get sofp (bo + 1) = Option.none)
    (hm0 : ρ.mo rs.idg bo) (hm1 : ρ.mo (rs.idg + 1) (bo + 1)) (hmf : ρ.mf rs.idg bo) :
    ∃ l' rs', lazeSect l0 l1 rs = some (l', rs') ∧
      RelB sofs sofp ρ l' ⟨Sure.bunt, Lazy.side bo true bo z0 ++ Lazy.side bo false (bo + 1) z1⟩ ∧
      rs'.sofs = rs.sofs ∧ rs'.idg = rs.idg + 2 := by
  have B0 := one_ent (e := (⟨rs.idg, [(rs.idg, true)], l0.sure⟩ : LazeEnt LS))
    (x := (⟨bo, [(bo, true)], z0.sure⟩ : LazyEnt LS)) hf0 hn0 hm0 (WayR.cons true hmf F2.nil)
    hR0.ned hR0.lok (BlkE.push true hmf hR0.ents)
  have B1 := one_ent (e := (⟨rs.idg + 1, [(rs.idg, false)], l1.sure⟩ : LazeEnt LS))
    (x := (⟨bo + 1, [(bo, false)], z1.sure⟩ : LazyEnt LS)) hf1 hn1 hm1
    (WayR.cons false hmf F2.nil) hR1.ned hR1.lok (BlkE.push false hmf hR1.ents)
  exact ⟨⟨SureO.bunt, lazeSide rs.idg true rs.idg l0 ++ lazeSide rs.idg false (rs.idg + 1) l1⟩,
    { rs with idg := rs.idg + 1 + 1 }, rfl, relB_bunt (B0.append B1), rfl, rfl⟩

/-! ## The branches of a fork -/

set_option maxHeartbeats 3200000 in
/-- **The branches of a `%6`**: the no branch, the yes branch, `+sect`, the condition, `+copy`. -/
theorem walk_fork {rpS rqS rrS : GoalS LS → SM LS (Laze LS)}
    {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hP : WalkF rpS rp) (hQ : WalkF rqS rq) (hR : WalkF rrS rr) (hqO : RunOK rqS)
    {gS : GoalS LS} {G1 G0 : CGoalL LS} {rb1 rb0 region : List Nat} {rs : Comp.RSt LS}
    {sA s1 s2 s4 st' : GenSf TM} {g3 : Gen TM} {ρ : Rens} {nex1 nex0 nexC nex : NextL LS}
    {K : List (LazyEnt LS)} {yes nuh : Nat}
    (hG1 : ∀ sofs sofp ρ, GoalR sofs sofp ρ gS G1) (hG0 : ∀ sofs sofp ρ, GoalR sofs sofp ρ gS G0)
    (hE1 : gEnts G1 = []) (hE0 : gEnts G0 = []) (hgE : (simpleS gS).ents = [])
    (ok : LazeOK rs.idg (simpleS gS)) (hI : StI ρ rs sA) (hO : Own sA.sofp K)
    (hK : ∀ k ∈ K, k.o < sA.g.bo)
    (hth1 : ∀ lb ∈ gTh G1, ThOK sA lb) (hth0 : ∀ lb ∈ gTh G0, ThOK sA lb)
    (e1 : rr G1 rb1 sA = some (nex1, s1)) (e0 : rq G0 rb0 s1 = some (nex0, s2))
    (hy : yes = s2.g.bo) (hn : nuh = s2.g.bo + 1) (hb3 : s2.g.bo + 2 ≤ g3.bo)
    (eP : rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region ({ s2 with g := g3 } : GenSf TM) = some (nexC, s4))
    (eC : copyLS nexC ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩ s4 =
      some (nex, st')) :
    ∃ l rs' ρ', sixBranch rpS rqS rrS gS rs = some (l, rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧
      StI ρ' rs' st' ∧ (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ sA.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get sA.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  subst hy hn
  -- the no branch; the jumps of the goal of the yes branch are held as entries of no soft label
  obtain ⟨D, hDdef⟩ : ∃ D : List (LazyEnt LS), D = (gTh G0).map (fun lb => (⟨lb, [], Sure.bunt⟩ : LazyEnt LS)) :=
    ⟨_, rfl⟩
  have hD : ∀ y ∈ D, y.o < sA.g.bo ∧ HoonMap.get sA.sofp y.o = Option.none := fun y hy => by
    rw [hDdef] at hy
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 hy
    exact hth0 lb hlb
  obtain ⟨l1, rs1, ρ1, eS1, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩ :=
    hR gS G1 rb1 rs sA s1 ρ nex1 (D ++ K) (hG1 _ _ _) ok hI
      (fun x hx => by rw [hE1] at hx; exact absurd hx List.not_mem_nil)
      (by rw [hE1]; show Own sA.sofp (D ++ K); exact own_dums (fun y hy => (hD y hy).2) hO)
      (fun k hk => by
        rcases List.mem_append.1 hk with hk | hk
        · exact (hD k hk).1
        · exact hK k hk) hth1 e1
  have th0' : ∀ lb ∈ gTh G0, ThOK s1 lb := fun lb hlb => by
    have hm : (⟨lb, [], Sure.bunt⟩ : LazyEnt LS) ∈ D ++ K :=
      List.mem_append_left _ (by rw [hDdef]; exact List.mem_map.2 ⟨lb, hlb, rfl⟩)
    have hk := K1 _ hm
    have t := hth0 lb hlb
    exact ⟨Nat.lt_of_lt_of_le t.1 bo1, hk.trans t.2⟩
  have O1' : Own s1.sofp (gEnts G0 ++ (nex1.laz.ents ++ K)) := by
    rw [hE0]
    exact O1.sub fun lb => by
      simp only [List.nil_append, List.map_append, List.count_append]
      omega
  -- the yes branch
  obtain ⟨l0, rs2, ρ2, eS0, le0, R0, I2, ok0, fr0, O2, bo2, id2, K2, sf2, th2⟩ :=
    hQ gS G0 rb0 rs1 s1 s2 ρ1 nex0 (nex1.laz.ents ++ K) (hG0 _ _ _) (ok.mono id1) I1
      (fun x hx => by rw [hE0] at hx; exact absurd hx List.not_mem_nil) O1'
      (fun k hk => by
        rcases List.mem_append.1 hk with hk | hk
        · exact (fr1 k hk).1
        · exact Nat.lt_of_lt_of_le (hK k hk) bo1) th0' e0
  have R1' : RelB rs2.sofs s2.sofp ρ2 l1 nex1.laz := R1.move le0
    (fun e he => sf2 e.o (ok1.ent e he).2.2) (fun x hx => K2 x (List.mem_append_left _ hx))
  have new0 : ∀ e ∈ l0.ents, rs1.idg ≤ e.o := fun e he => by
    have h := (SR.got (hqO gS rs1 (ok.mono id1)) eS0).2.2 e he
    rw [hgE] at h
    exact old_nil h
  -- `+sect`
  have le3 : ρ2.Le (ρ2.addSect rs2.idg s2.g.bo) := Rens.le_addSect _ _ _
  have hn0 : HoonMap.get s2.sofp s2.g.bo = Option.none := labOK_none I2.lab _ (Nat.le_refl _)
  have hn1 : HoonMap.get s2.sofp (s2.g.bo + 1) = Option.none := labOK_none I2.lab _ (Nat.le_succ _)
  obtain ⟨lz, rs3, eSz, RZ, sofs3, id3⟩ := sect_core (rs := rs2) (bo := s2.g.bo)
    (R0.move le3 (fun _ _ => rfl) (fun _ _ => rfl)) (R1'.move le3 (fun _ _ => rfl) (fun _ _ => rfl))
    (I2.fresh _ (Nat.le_refl _)) (I2.fresh _ (Nat.le_succ _)) hn0 hn1
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  have I3 : StI (ρ2.addSect rs2.idg s2.g.bo) rs3 ({ s2 with g := g3 } : GenSf TM) :=
    I2.addSect id3 sofs3 hb3 rfl
  obtain ⟨_, okZ, _⟩ := SR.got (lazeSect_ret ok0 (ok1.mono id2) (fun e0 h0 e1 h1 => by
    have a := new0 e0 h0
    have b := (ok1.ent e1 h1).2.2
    omega)) eSz
  have frZ : ∀ x ∈ Lazy.side s2.g.bo true s2.g.bo nex0.laz ++ Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz,
      x.o < g3.bo ∧ sureEmpty x.sure = false := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact side_fr (by omega) (fun e he => ⟨by have := (fr0 e he).1; omega, (fr0 e he).2⟩) x hx
    · exact side_fr (by omega) (fun e he => ⟨by have := (fr1 e he).1; omega, (fr1 e he).2⟩) x hx
  have OZ : Own s2.sofp ((Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz) ++ K) := fun lb p hs => by
    have hlt := I2.lab lb p hs
    have := O2 lb p hs
    simp only [List.map_append, List.count_append] at this ⊢
    rw [side_count _ _ _ _ (by omega : lb ≠ s2.g.bo), side_count _ _ _ _ (by omega : lb ≠ s2.g.bo + 1)]
    omega
  -- the condition
  obtain ⟨lc, rs4, ρ4, eSc, le4, Rc, I4, okc, frc, O4, bo4, id4, K4, sf4, th4⟩ :=
    hP GoalS.pick (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region rs3
      ({ s2 with g := g3 } : GenSf TM) s4 (ρ2.addSect rs2.idg s2.g.bo) nexC
      ((Lazy.side s2.g.bo true s2.g.bo nex0.laz ++ Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz) ++ K)
      (GoalR.pick _ _) (lazeOK_this _) I3 (fun x hx => absurd hx List.not_mem_nil) OZ
      (fun k hk => by
        show k.o < g3.bo
        rcases List.mem_append.1 hk with hk | hk
        · exact (frZ k hk).1
        · have := hK k hk
          omega)
      (fun lb hlb => by
        rcases List.mem_cons.1 hlb with e | hlb
        · rw [e]
          exact ⟨by show s2.g.bo < g3.bo; omega, hn0⟩
        · rw [List.mem_singleton.1 hlb]
          exact ⟨by show s2.g.bo + 1 < g3.bo; omega, hn1⟩) eP
  have bo4' : g3.bo ≤ s4.g.bo := bo4
  have RZ' : RelB rs4.sofs s4.sofp ρ4 lz
      ⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++ Lazy.side s2.g.bo false (s2.g.bo + 1) nex1.laz⟩ :=
    RZ.move le4 (fun e he => (sf4 e.o (okZ.ent e he).2.2).trans (by rw [sofs3]))
      (fun x hx => K4 x (List.mem_append_left _ hx))
  obtain ⟨l, eCp, RC, IC, frC, OC, boC, sofC, thC⟩ := copy_step I4 Rc RZ' okc (okZ.mono id4) frc
    (fun e he => ⟨by have := (frZ e he).1; omega, (frZ e he).2⟩) O4 eC
  refine ⟨l, rs4, ρ4, ?_, le1.trans (le0.trans (le3.trans le4)), RC, IC, frC, OC, by omega, by omega, ?_, ?_,
    thC⟩
  · unfold sixBranch
    exact sm_bind eS1 (sm_bind eS0 (sm_bind eSz (sm_bind eSc eCp)))
  · intro k hk
    rw [sofC]
    exact (K4 k (List.mem_append_right _ hk)).trans ((K2 k (List.mem_append_right _ hk)).trans
      (K1 k (List.mem_append_right _ hk)))
  · intro i hi
    rw [sf4 i (by omega), sofs3, sf2 i (by omega), sf1 i hi]

set_option maxHeartbeats 3200000 in
/-- **The case `%6` under a goal `%next` with no entry**: `+fork-sure`, then the branches. -/
theorem walk_sixSimple {rpS rqS rrS : GoalS LS → SM LS (Laze LS)}
    {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hP : WalkF rpS rp) (hQ : WalkF rqS rq) (hR : WalkF rrS rr) (hqO : RunOK rqS)
    {lS : Laze LS} {sur : Sure LS} {th : Jmp} {region : List Nat} {rs : Comp.RSt LS} {st st' : GenSf TM}
    {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (hlS : lS.ents = []) (hned : lS.sure.ned = needToOrd sur.ned) (hlok : SetEq lS.sure.lok sur.lok)
    (ok : LazeOK rs.idg lS) (hI : StI ρ rs st) (hO : Own st.sofp K) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (hrun : sixNextSimpleCS rp rq rr ⟨sur, []⟩ th region st = some (nex, st')) :
    ∃ l rs' ρ', sixBranch rpS rqS rrS (GoalS.next lS) rs = some (l, rs') ∧ ρ.Le ρ' ∧
      RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨sS, entsS⟩ := lS
  dsimp only at hlS hned hlok
  subst hlS
  unfold sixNextSimpleCS at hrun
  obtain ⟨o0, sa, ea, hrun⟩ := bind_some hrun
  obtain ⟨ga, fa, rfl⟩ := liftS_inv ea
  obtain ⟨o1, sb, eb, hrun⟩ := bind_some hrun
  obtain ⟨gb, fb, rfl⟩ := liftS_inv eb
  obtain ⟨⟨s0, s1⟩, sc, ec, hrun⟩ := bind_some hrun
  obtain ⟨gc, fc, rfl⟩ := liftS_inv ec
  obtain ⟨rid, sd, ed, hrun⟩ := bind_some hrun
  obtain ⟨gd, fd, rfl⟩ := liftS_inv ed
  obtain ⟨cB, se, ee, hrun⟩ := bind_some hrun
  obtain ⟨ge, fe, rfl⟩ := liftS_inv ee
  obtain ⟨nex1, s1', e1, hrun⟩ := bind_some hrun
  obtain ⟨cW, sf, ef, hrun⟩ := bind_some hrun
  obtain ⟨gf, ff, rfl⟩ := liftS_inv ef
  obtain ⟨nex0, s2, e0, hrun⟩ := bind_some hrun
  obtain ⟨⟨lazy, yes, nuh⟩, sg, eg, hrun⟩ := bind_some hrun
  obtain ⟨gg, fg, rfl⟩ := liftS_inv eg
  obtain ⟨nexC, s4, eP, eC⟩ := bind_some hrun
  obtain ⟨rfl, ba'⟩ := oo_inv fa
  have ba : ga.bo = st.g.bo + 1 := ba'
  obtain ⟨rfl, bb'⟩ := oo_inv fb
  have bb : gb.bo = ga.bo + 1 := bb'
  have hRel : ∀ (sofs : LS) (sofp : TM SoftPart) (ρ : Rens),
      RelB sofs sofp ρ (⟨sS, []⟩ : Laze LS) (⟨sur, []⟩ : Lazy LS) := fun _ _ _ => ⟨hned, hlok, BlkE.nil⟩
  have bc : gc.bo = gb.bo + 1 := (fork_rel (hRel rs.sofs st.sofp ρ) fc).2.2
  have bd : gd.bo = gc.bo := idM_inv fd
  have hge : gd = ge := (getCond_inv fe).symm
  subst hge
  have hgf := getCond_inv ff
  subst hgf
  obtain ⟨hres, hbg⟩ := sect_inv fg
  cases hres
  have IA : StI ρ rs ({ st with g := gd } : GenSf TM) := hI.gen (by omega)
  have thA1 : ThOK ({ st with g := gd } : GenSf TM) ga.bo :=
    ⟨by show ga.bo < gd.bo; omega, labOK_none hI.lab _ (by omega)⟩
  have thA0 : ThOK ({ st with g := gd } : GenSf TM) st.g.bo :=
    ⟨by show st.g.bo < gd.bo; omega, labOK_none hI.lab _ (Nat.le_refl _)⟩
  obtain ⟨l, rs', ρ', eS, le, R', I', fr', O', bo', id', Kf', sf', th'⟩ :=
    walk_fork hP hQ hR hqO (gS := GoalS.next (⟨sS, []⟩ : Laze LS))
      (G1 := CGoalL.next (ofSure s1) (jmp0 ga.bo)) (G0 := CGoalL.next (ofSure s0) (jmp0 st.g.bo))
      (sA := ({ st with g := gd } : GenSf TM)) (g3 := gg) (K := K)
      (fun sofs sofp ρ => GoalR.next _ (fork_rel (hRel sofs sofp ρ) fc).2.1)
      (fun sofs sofp ρ => GoalR.next _ (fork_rel (hRel sofs sofp ρ) fc).1)
      rfl rfl rfl ok IA hO (fun k hk => by have := hK k hk; show k.o < gd.bo; omega)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact thA1)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact thA0)
      e1 e0 rfl rfl hbg eP eC
  have bo'' : gd.bo ≤ st'.g.bo := bo'
  exact ⟨l, rs', ρ', eS, le, R', I', fr', O', by omega, id', Kf', sf', th'⟩

set_option maxHeartbeats 3200000 in
/-- **The case `%6` under `%done` or `%pick`**: the branches from the goal itself. -/
theorem walk_sixInline {rpS rqS rrS : GoalS LS → SM LS (Laze LS)}
    {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hP : WalkF rpS rp) (hQ : WalkF rqS rq) (hR : WalkF rrS rr) (hqO : RunOK rqS)
    {gS : GoalS LS} {G : CGoalL LS} {region : List Nat} {rs : Comp.RSt LS} {st st' : GenSf TM}
    {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (hG : ∀ sofs sofp ρ, GoalR sofs sofp ρ gS G) (hE : gEnts G = []) (hgE : (simpleS gS).ents = [])
    (ok : LazeOK rs.idg (simpleS gS)) (hI : StI ρ rs st) (hO : Own st.sofp K) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (hth : ∀ lb ∈ gTh G, ThOK st lb)
    (hrun : (do
      let nex1 ← rr G region
      let nex0 ← rq G region
      let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
      let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
      liftS (setTag yes region)
      liftS (setTag nuh region)
      if nex0.th.args ≠ [] then fun _ => Option.none else
      if nex1.th.args ≠ [] then fun _ => Option.none else
      let lazy : Lazy LS := ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      copyLS nexCond lazy : CMS TM (NextL LS)) st = some (nex, st')) :
    ∃ l rs' ρ', sixBranch rpS rqS rrS gS rs = some (l, rs') ∧ ρ.Le ρ' ∧
      RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨nex1, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨nex0, s2, e0, hrun⟩ := bind_some hrun
  obtain ⟨yes, sY, eY, hrun⟩ := bind_some hrun
  obtain ⟨gY, fY, rfl⟩ := liftS_inv eY
  obtain ⟨nuh, sN, eN, hrun⟩ := bind_some hrun
  obtain ⟨gN, fN, rfl⟩ := liftS_inv eN
  obtain ⟨u1, sT, eT, hrun⟩ := bind_some hrun
  obtain ⟨gT, fT, rfl⟩ := liftS_inv eT
  obtain ⟨u2, sU, eU, hrun⟩ := bind_some hrun
  obtain ⟨gU, fU, rfl⟩ := liftS_inv eU
  obtain ⟨hy, bY'⟩ := emit_inv fY
  have bY : gY.bo = s2.g.bo + 1 := bY'
  obtain ⟨hn', bN'⟩ := emit_inv fN
  have hn : nuh = s2.g.bo + 1 := hn'.trans bY
  have bN : gN.bo = gY.bo + 1 := bN'
  have bT : gT.bo = gN.bo := setTag_inv fT
  have bU : gU.bo = gT.bo := setTag_inv fU
  by_cases a0 : nex0.th.args ≠ []
  · rw [if_pos a0] at hrun
    have h' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, st') := hrun
    cases h'
  rw [if_neg a0] at hrun
  by_cases a1 : nex1.th.args ≠ []
  · rw [if_pos a1] at hrun
    have h' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, st') := hrun
    cases h'
  rw [if_neg a1] at hrun
  obtain ⟨nexC, s4, eP, eC⟩ := bind_some hrun
  exact walk_fork hP hQ hR hqO (g3 := gU) hG hG hE hE hgE ok hI hO hK hth hth e1 e0 hy hn (by omega) eP eC

/-! ## `+run-shape` at `%6` under `%next` -/

theorem sixShape_some {rp rq rr : GoalS LS → SM LS (Laze LS)} {q r : Nomm} {laz l' : Laze LS}
    {rs : Comp.RSt LS} {x : Laze LS × Comp.RSt LS}
    (hn : (!(noneEq (⟨SureO.bunt, laz.ents⟩ : Laze LS))) = true)
    (e : lazeLerf rs.sofs laz q r = some (some l'))
    (hb : sixBranch rp rq rr (GoalS.next l') rs = some x) : sixShape rp rq rr q r laz rs = some x := by
  unfold sixShape
  rw [if_pos hn]
  exact sm_bind (m := (MonadState.get : SM LS (Comp.RSt LS))) (a := rs) (st1 := rs) rfl
    (sm_bind (m := shLiftS (lazeLerf rs.sofs laz q r)) (a := some l') (st1 := rs) (by rw [e]; rfl) hb)

theorem sixShape_none {rp rq rr : GoalS LS → SM LS (Laze LS)} {q r : Nomm} {laz : Laze LS}
    {rs : Comp.RSt LS} {x : Laze LS × Comp.RSt LS}
    (hn : (!(noneEq (⟨SureO.bunt, laz.ents⟩ : Laze LS))) = true)
    (e : lazeLerf rs.sofs laz q r = some Option.none)
    (hb : sixBranch rp rq rr (GoalS.next thisL) rs = some x) : sixShape rp rq rr q r laz rs = some x := by
  unfold sixShape
  rw [if_pos hn]
  exact sm_bind (m := (MonadState.get : SM LS (Comp.RSt LS))) (a := rs) (st1 := rs) rfl
    (sm_bind (m := shLiftS (lazeLerf rs.sofs laz q r)) (a := Option.none) (st1 := rs) (by rw [e]; rfl) hb)

theorem sixShape_empty {rp rq rr : GoalS LS → SM LS (Laze LS)} {q r : Nomm} {laz : Laze LS} {rs : Comp.RSt LS}
    {x : Laze LS × Comp.RSt LS} (hn : ¬ ((!(noneEq (⟨SureO.bunt, laz.ents⟩ : Laze LS))) = true))
    (hb : sixBranch rp rq rr (GoalS.next ⟨laz.sure, []⟩) rs = some x) :
    sixShape rp rq rr q r laz rs = some x := by
  unfold sixShape
  rw [if_neg hn]
  exact hb

/-- Entries that need something are not "none-equivalent". -/
theorem noneEquiv_ents {ents : List (LazyEnt LS)} (fr : ∀ x ∈ ents, sureEmpty x.sure = false)
    (h : noneEquivalentL (⟨Sure.bunt, ents⟩ : Lazy LS) = true) : ents = [] := by
  cases ents with
  | nil => rfl
  | cons a r =>
    have ha := fr a List.mem_cons_self
    unfold noneEquivalentL at h
    simp [List.all_cons, ha] at h

/-! ## The case -/

set_option maxHeartbeats 3200000 in
/-- **The case `%6`.** -/
theorem walk_n6 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q r : Nomm}
    (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) (hr : WalkAt senv env snd r) :
    WalkAt senv env snd (Nomm.n6 p q r) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp sup hs.1 hsup
  have hQ := hq sup hs.2.1 hsup
  have hR := hr sup hs.2.2 hsup
  have hqO : RunOK (runShape senv sup q) := runShape_ret senv q sup hs.2.1 hsup
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  suffices h : ∃ l rs' ρ', runShape senv sup (Nomm.n6 p q r) gS rs = some (l, rs') ∧ ρ.Le ρ' ∧
      RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there by
    obtain ⟨l, rs', ρ', eS, le, R', I', fr', O', bo', id', Kf', sf', th'⟩ := h
    exact ⟨l, rs', ρ', eS, le, R', I', lazeOK_final hs hsup hgo eS, fr', O', bo', id', Kf', sf', th'⟩
  cases hG with
  | done =>
    dsimp only at hrun
    have eSh : runShape senv sup (Nomm.n6 p q r) (GoalS.done : GoalS LS) =
        sixBranch (runShape senv sup p) (runShape senv sup q) (runShape senv sup r) GoalS.done := by
      rw [runShape]
      intro l h
      cases h
    rw [eSh]
    exact walk_sixInline hP hQ hR hqO (G := CGoalL.done) (fun _ _ _ => GoalR.done) rfl rfl hgo hI hO.right hK
      hth hrun
  | pick z o =>
    dsimp only at hrun
    have eSh : runShape senv sup (Nomm.n6 p q r) (GoalS.pick : GoalS LS) =
        sixBranch (runShape senv sup p) (runShape senv sup q) (runShape senv sup r) GoalS.pick := by
      rw [runShape]
      intro l h
      cases h
    rw [eSh]
    exact walk_sixInline hP hQ hR hqO (G := CGoalL.pick z o) (fun _ _ _ => GoalR.pick z o) rfl rfl hgo hI
      hO.right hK hth hrun
  | @next l laz th R =>
    dsimp only at hrun
    unfold sixNextLCS at hrun
    have fr0 : ∀ x ∈ laz.ents, sureEmpty x.sure = false := fun x hx => (hfr x hx).2
    have eq0 : noneEq (⟨SureO.bunt, l.ents⟩ : Laze LS) = noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) :=
      noneEq_rel (relB_bunt R.ents) (fun e he => (hgo.ent e he).2.1) fr0
    have eSh : runShape senv sup (Nomm.n6 p q r) (GoalS.next l) =
        sixShape (runShape senv sup p) (runShape senv sup q) (runShape senv sup r) q r l := by
      rw [runShape]
    rw [eSh]
    by_cases hn : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
    · rw [if_pos hn] at hrun
      have hnS : (!(noneEq (⟨SureO.bunt, l.ents⟩ : Laze LS))) = true := by rw [eq0]; exact hn
      obtain ⟨ler, s1, eL, hrun2⟩ := bind_some hrun
      clear hrun
      obtain ⟨res', eLz, hres⟩ := lerf_rel_blocks (sofs := rs.sofs) (ρ := ρ) (l := l)
        (nex := (⟨laz, th⟩ : NextL LS)) R hgo.sure.1 eL
      obtain ⟨oL, eo, ho⟩ := lazeLerf_ret rs.sofs hgo hs.2.1.axis hs.2.2.axis
      have eo' : lazeLerf rs.sofs l q r = some oL := eo
      rw [eLz] at eo'
      cases eo'
      rcases hres with ⟨rfl, rfl, rfl⟩ | ⟨nx, l', rfl, rfl, Rl, hl', hnx⟩
      · -- `+lerf` answers `~`: `+kerf`
        dsimp only at hrun2
        obtain ⟨⟨out, pro⟩, s2, eK, hrun3⟩ := bind_some hrun2
        obtain ⟨F, rfl, hb, hno, ks⟩ := kerfS_frm hI.lab eK
        obtain ⟨I1, O1, K1⟩ := eat_step F ks hI hO hK
        obtain ⟨l2, rs', ρ', eS, le, R', I', fr', O', bo', id', Kf', sf', th'⟩ :=
          walk_sixSimple hP hQ hR hqO (lS := thisL) (sur := ⟨Need.this pro, HoonSet.empty⟩) rfl rfl
            (fun _ => Iff.rfl) (lazeOK_this _) I1 O1 (fun k hk => Nat.lt_of_lt_of_le (hK k hk) F.bo) hrun3
        exact ⟨l2, rs', ρ', sixShape_none hnS eLz eS, le, R', I', fr', O', Nat.le_trans F.bo bo', id',
          fun k hk => (Kf' k hk).trans (K1 k hk), sf', th'⟩
      · -- `+lerf` answers a need
        dsimp only at hrun2
        obtain ⟨F, thl, thn, ks⟩ := lerfS_frm hI.lab eL
        obtain ⟨I1, O1, K1⟩ := eat_step F ks hI hO hK
        obtain ⟨⟨nsur, nents⟩, nth⟩ := nx
        dsimp only at hnx
        subst hnx
        obtain ⟨l2, rs', ρ', eS, le, R', I', fr', O', bo', id', Kf', sf', th'⟩ :=
          walk_sixSimple hP hQ hR hqO (lS := l') (sur := nsur) hl' Rl.ned Rl.lok (ho l' rfl).1 I1 O1
            (fun k hk => Nat.lt_of_lt_of_le (hK k hk) F.bo) hrun2
        exact ⟨l2, rs', ρ', sixShape_some hnS eLz eS, le, R', I', fr', O', Nat.le_trans F.bo bo', id',
          fun k hk => (Kf' k hk).trans (K1 k hk), sf', th'⟩
    · rw [if_neg hn] at hrun
      have hnS : ¬ ((!(noneEq (⟨SureO.bunt, l.ents⟩ : Laze LS))) = true) := by rw [eq0]; exact hn
      have ht : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true := by
        cases hb : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) with
        | true => rfl
        | false => rw [hb] at hn; exact absurd rfl hn
      have hz : laz.ents = [] := noneEquiv_ents fr0 ht
      obtain ⟨lsur, lents⟩ := laz
      dsimp only at hz
      subst hz
      obtain ⟨l2, rs', ρ', eS, le, R', I', fr', O', bo', id', Kf', sf', th'⟩ :=
        walk_sixSimple hP hQ hR hqO (lS := ⟨l.sure, []⟩) (sur := lsur) rfl R.ned R.lok
          ⟨hgo.sure, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩ hI hO.right hK hrun
      exact ⟨l2, rs', ρ', sixShape_empty hnS eS, le, R', I', fr', O', bo', id', Kf', sf', th'⟩


/-! ## The case `%2`, indirect call -/

set_option maxHeartbeats 1600000 in
/-- **The case `%2` with no call information** (an indirect call): the goal made simple, `+kerf` of its need,
then the two sub-runs from one register each.  (The direct call, where a soft entry is born, is not proved.) -/
theorem walk_n2_ind {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hc : env.cod = senv.pure) (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n2 p q Option.none) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp sup hs.2.1 hsup
  have hQ := hq sup hs.2.2 hsup
  have hcp : hinted env.cod p = hinted senv.pure p := by rw [hc]
  have hhp := Total.ShOK.hinted hs.2.1
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  unfold callLS at hrun
  dsimp only at hrun
  obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
  obtain ⟨R, b1, en, tb, tn⟩ := simple_step hG (labOK_none hI.lab) hth eS
  obtain ⟨⟨out, pro⟩, s2, e2, hrun⟩ := bind_some hrun
  have IA : StI ρ rs ({ st with g := g1 } : GenSf TM) := hI.gen b1
  obtain ⟨F, -, -, -, ks⟩ := kerfS_frm IA.lab e2
  have hO' : Own st.sofp (next.laz.ents ++ K) := by rw [en]; exact hO
  obtain ⟨I1, O1, K1⟩ := eat_step F ks IA hO' (fun k hk => by have := hK k hk; show k.o < g1.bo; omega)
  have fb : g1.bo ≤ s2.g.bo := F.bo
  obtain ⟨rSub, s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
  obtain ⟨rFol, s4, e4, hrun⟩ := bind_some hrun
  obtain ⟨g4, f4, rfl⟩ := liftS_inv e4
  obtain ⟨oN, s5, e5, hrun⟩ := bind_some hrun
  obtain ⟨g5, f5, rfl⟩ := liftS_inv e5
  have b3 : g3.bo = s2.g.bo := re_inv f3
  have b4 : g4.bo = g3.bo := re_inv f4
  obtain ⟨rfl, b5'⟩ := emit_inv f5
  have b5 : g5.bo = g4.bo + 1 := b5'
  obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
    walk_bin (senv := senv) (y := p) (g1 := thisL) (g2 := thisL) (z1 := lazyReg rSub) (z2 := lazyReg rFol)
      (sB := ({ ({ ({ s2 with g := g3 } : GenSf TM) with g := g4 } : GenSf TM) with g := g5 } : GenSf TM))
      (th2 := jmp0 g4.bo) hP hQ hcp hhp (fun _ _ _ => relB_sure rfl (fun _ => Iff.rfl) rfl)
      (fun _ _ _ => relB_sure rfl (fun _ => Iff.rfl) rfl) lazeOK_this lazeOK_this
      (I1.same rfl (by show s2.g.bo ≤ g5.bo; omega)) O1
      (fun k hk => by have := hK k hk; show k.o < g5.bo; omega)
      ⟨by show g4.bo < g5.bo; omega, labOK_none I1.lab _ (by show s2.g.bo ≤ g4.bo; omega)⟩ hrun
  have boN' : g5.bo ≤ st'.g.bo := boN
  have eSh : runShape senv sup (Nomm.n2 p q Option.none) gS rs = some (l, rs') := by
    rw [runShape]
    exact eN
  exact ⟨l, rs', ρ', eSh, le, RN, IN, lazeOK_final hs hsup hgo eSh, frN, ON, by omega, idN,
    fun k hk => (KN k hk).trans (K1 k hk), sfN, thN⟩


/-! ## Every nomm, from the two cases where a soft entry is born -/

/-- **The law of the walk at every nomm**, from its two cases that are NOT proved: the direct call and `%mean`,
where the entry of a soft call is born.  Every other arm is a theorem above and in `FinShapeWalk.lean`. -/
theorem walkAt_all {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    (hc : env.cod = senv.pure) (hsn : ∀ nom ned b, soundS senv nom ned = some b → snd nom ned = b)
    (h2 : ∀ (p q : Nomm) (b : Bell) (k : Option Noun), WalkAt senv env snd p → WalkAt senv env snd q →
      WalkAt senv env snd (Nomm.n2 p q (some (b, k))))
    (hm : ∀ (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun), WalkAt senv env snd p →
      WalkAt senv env snd q → WalkAt senv env snd (Nomm.mean p b q body k)) :
    ∀ nm : Nomm, WalkAt senv env snd nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => exact walk_cons hc ihp ihq
  | n0 ax => exact walk_n0 ax
  | n1 k => exact walk_n1 k
  | n2 p q info ihp ihq =>
    cases info with
    | none => exact walk_n2_ind hc ihp ihq
    | some x =>
      obtain ⟨b, k⟩ := x
      exact h2 p q b k ihp ihq
  | n3 p ih => exact walk_n3 ih
  | n4 p ih => exact walk_n4 ih
  | n5 p q ihp ihq => exact walk_n5 hc ihp ihq
  | n6 p q r ihp ihq ihr => exact walk_n6 ihp ihq ihr
  | n7 p q ihp ihq => exact walk_n7 ihp ihq
  | n10 a v q ihv ihq => exact walk_n10 hc ihv ihq
  | n11s tag q body ih => exact walk_n11s hsn ih
  | n11d tag h q body ihh ihq => exact walk_n11d hc hsn ihh ihq
  | n12 p q ihp ihq => exact walk_n12 hc ihp ihq
  | mean p b q body k ihp ihq => exact hm p b q body k ihp ihq

/-- **`SimSum T` from the two cases where a soft entry is born** (and (S-STATIC) of the nomms of the table), on
the environments of the driver. -/
theorem simSum_of_births {T : Tab}
    (hsh : ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm), T.inl b = some nm →
      StOK scc ml [] c → Total.ShOK (senvOf T scc ml [] c) nm)
    (h2 : ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache), StOK scc ml [] c →
      ∀ (p q : Nomm) (b : Bell) (k : Option Noun),
        WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) p →
        WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) q →
        WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) (Nomm.n2 p q (some (b, k))))
    (hm : ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache), StOK scc ml [] c →
      ∀ (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun),
        WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) p →
        WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) q →
        WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) (Nomm.mean p b q body k)) :
    SimSum T :=
  simSum_of_walk hsh fun scc ml c b nm hinl hst =>
    walkAt_all (senv := senvOf T scc ml [] c) (env := envOf T scc ml [] c) rfl
      (fun nom ned bb h => by
        show (soundFar T.code 3 nom ned).getD false = bb
        rw [show soundFar T.code 3 nom ned = some bb from h]
        rfl)
      (h2 scc ml c hst) (hm scc ml c hst) nm

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms walkAt_all
open Formalization.SkaModel.RunSpec.Drv in
#print axioms simSum_of_births
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_n2_ind
open Formalization.SkaModel.RunSpec.Drv in
#print axioms sect_inv
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_fork
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_sixSimple
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_sixInline
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_n6
