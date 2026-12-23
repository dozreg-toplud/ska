import lemmas.RunS.RunVwComb
import lemmas.RunS.RunEquiv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view clauses at the leaf steps of the walk (track VL, run one, 2026-12-23)

What the leaf steps (`%1`, `%0`, ..) pay the field `vw` of `Post` / `PostN0` with, beside the combinators of
`RunVwComb.lean` (track V):

* **`VwF.same`**: a step toward a flat goal that changes no block and hands back a head of the goal with no
  need (`[%1 0]` / `[%1 1]` toward `%pick`).
* **`VwN.viewEq`**: a step toward a goal with a need whose view behind IS the view before, with another list of
  entries (`[%0 ax]`: `+soft-from` names the soft labels of the entries anew, `+from` wraps the needs).
* `viewE_noFill`, **`VwN.unsure`** (entries that name no register have no fill; `PostN.unsure`), **`VwN.rewBase`**
  (the base state with `re-gen` set back; the twin of `VwF.base`), `GoalN.sureOnly`, `noneEq_noFill`.
* `ownF`, `softF`, `entOwnL_flat`, `entSoftL_flat`, `ownF_pair`, `softF_pair`, **`viewE_entsEq`**: the view of two
  lists of entries that agree entry by entry (the same registers, the same head block of the soft call, the same
  block for an entry at a block) is the same view.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. A flat goal, the view the same -/

/-- **A step toward a flat goal with the heads `H` that leaves the blocks, the proxies, the calls and the soft
labels as they are and hands back a head of the goal with no need** (`[%1 0]`, `[%1 1]` toward `[%pick z o]`). -/
theorem VwF.same {s s' : GenSf TM} {H : List Nat} {t : Jmp} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) (ht : t.there ∈ H) :
    VwF s s' H ⟨ofSure Sure.bunt, t⟩ := by
  have hV : ∀ ents, viewE ents s' = viewE ents s := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F _ => ?_, fun F X _ _ _ hND hNS => ?_, fun F _ _ h0 => ?_⟩
  · show LiveRel (viewE F s) (viewE F s') H [] [t.there] []
    exact LiveRel.sameView (hV _) (fun h' hh' => by rw [List.mem_singleton.1 hh']; exact ht)
      (fun _ h => by cases h)
  · show ArgND (viewE F s') ∧ ArgNS (viewE F s') t.there X
    rw [hV]
    exact ⟨hND, hNS _ ht⟩
  · show SrcNDv (viewE F s') s'
    rw [hV]
    exact SrcNDv.eq hc hso h0

/-! ## 2. A goal with a need, the view the same under another list of entries -/

/-- **A step toward `[%next laz th]` whose view behind is the view before** (for every list of entries in flight
that the law admits), handing back the goal's target with the registers of the goal's sure need. -/
theorem VwN.viewEq {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS}
    (hth : nex.th.there = th.there) (hsu : flattenNeed nex.laz.sure.ned = flattenNeed laz.sure.ned)
    (hc : sb.g.cond = sa.g.cond) (hso : sb.soft = sa.soft)
    (hV : ∀ F, FlightOK sa F → FlightApart sa laz F →
      viewE (nex.laz.ents ++ F) sb = viewE (laz.ents ++ F) sa) : VwN sa sb laz th nex := by
  refine ⟨fun F hF hA => ?_, fun F X hF hA _ _ hND hNS => ?_, fun F hF hA _ h0 => ?_⟩
  · have e := hV F hF hA
    exact LiveRel.same (fun k r h => by rw [e] at h; exact h)
      (fun h' hh' => by rw [List.mem_singleton.1 hh', hth]; exact List.mem_singleton.2 rfl)
      (fun r hr => by rw [hsu]; exact hr)
  · show ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)
    rw [hV F hF hA, hth, hsu]
    exact ⟨hND, hNS⟩
  · show SrcNDv (viewE (nex.laz.ents ++ F) sb) sb
    rw [hV F hF hA]
    exact SrcNDv.eq hc hso h0

/-! ## 3. Two lists of entries with the same fills -/

theorem filter_flatMap_ite {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ l : List α, (l.filter p).flatMap f = l.flatMap (fun a => if p a = true then f a else [])
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.flatMap_cons]
    by_cases h : p a = true
    · rw [if_pos h, if_pos h, List.flatMap_cons, filter_flatMap_ite p f l]
    · rw [if_neg h, if_neg h, filter_flatMap_ite p f l]
      rfl

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The fill of one entry in front of the block `k`. -/
def ownF (s : GenSf TM) (k : Nat) (e : LazyEnt LS) : List Nat :=
  if (softHome s e.o == Option.none && e.o == k) = true then flattenNeed e.sure.ned else []

/-- The fill of one entry at the end of the head block `k`. -/
def softF (s : GenSf TM) (k : Nat) (e : LazyEnt LS) : List Nat :=
  if (softHome s e.o == some k) = true then flattenNeed e.sure.ned else []

theorem entOwnL_flat (ents : List (LazyEnt LS)) (s : GenSf TM) (k : Nat) :
    entOwnL ents s k = ents.flatMap (ownF s k) :=
  filter_flatMap_ite _ _ ents

theorem entSoftL_flat (ents : List (LazyEnt LS)) (s : GenSf TM) (k : Nat) :
    entSoftL ents s k = ents.flatMap (softF s k) :=
  filter_flatMap_ite _ _ ents

/-- Two entries with the same registers, the same head block of the soft call, and (when at a block) the same
block have the same fill in front of every block. -/
theorem ownF_pair {s s' : GenSf TM} {e e' : LazyEnt LS} (h1 : softHome s' e'.o = softHome s e.o)
    (h2 : softHome s e.o = Option.none → e'.o = e.o)
    (h3 : flattenNeed e'.sure.ned = flattenNeed e.sure.ned) (k : Nat) : ownF s' k e' = ownF s k e := by
  unfold ownF
  rw [h1, h3]
  cases hh : softHome s e.o with
  | none => rw [h2 hh]
  | some x => simp

/-- Two entries with the same registers and the same head block of the soft call have the same fill at the end
of every head block. -/
theorem softF_pair {s s' : GenSf TM} {e e' : LazyEnt LS} (h1 : softHome s' e'.o = softHome s e.o)
    (h3 : flattenNeed e'.sure.ned = flattenNeed e.sure.ned) (k : Nat) : softF s' k e' = softF s k e := by
  unfold softF
  rw [h1, h3]

/-- **The view of two lists of entries with the same fills at every block**, beside entries in flight whose soft
labels read the same: the same view. -/
theorem viewE_entsEq {ents ents' F : List (LazyEnt LS)} {s s' : GenSf TM} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hown : ∀ k, ents'.flatMap (ownF s' k) = ents.flatMap (ownF s k))
    (hsoft : ∀ k, ents'.flatMap (softF s' k) = ents.flatMap (softF s k))
    (hF : ∀ e ∈ F, softHome s' e.o = softHome s e.o) :
    viewE (ents' ++ F) s' = viewE (ents ++ F) s := by
  funext k
  by_cases hk : k = 0
  · rw [hk, viewE_zero, viewE_zero]
  · have f1 : F.flatMap (ownF s' k) = F.flatMap (ownF s k) :=
      flatMap_congr_mem (fun e he => ownF_pair (hF e he) (fun _ => rfl) rfl k)
    have f2 : F.flatMap (softF s' k) = F.flatMap (softF s k) :=
      flatMap_congr_mem (fun e he => softF_pair (hF e he) rfl k)
    have e1 : entOwnL (ents' ++ F) s' k = entOwnL (ents ++ F) s k := by
      rw [entOwnL_flat, entOwnL_flat, List.flatMap_append, List.flatMap_append, hown k, f1]
    have e2 : entSoftL (ents' ++ F) s' k = entSoftL (ents ++ F) s k := by
      rw [entSoftL_flat, entSoftL_flat, List.flatMap_append, List.flatMap_append, hsoft k, f2]
    rw [viewE_ne _ s' hk, viewE_ne _ s hk, hbl, hc, hso, e1, e2]

/-! ## 4. Entries that name no register -/

/-- Entries whose needs name no register have no fill: the view without them is the same view. -/
theorem viewE_noFill {ents F : List (LazyEnt LS)} {s : GenSf TM}
    (hn : ∀ e ∈ ents, flattenNeed e.sure.ned = []) : viewE (ents ++ F) s = viewE F s := by
  have h := viewE_entsEq (ents := []) (ents' := ents) (F := F) (s := s) (s' := s) rfl rfl rfl
    (fun k => flatMap_nil_of (fun e he => by unfold ownF; rw [hn e he]; simp))
    (fun k => flatMap_nil_of (fun e he => by unfold softF; rw [hn e he]; simp))
    (fun _ _ => rfl)
  exact h

/-- **A call toward the sure part of a need whose entries name no register is a call toward the need**
(`PostN.unsure`: the dropped call, `[%5 p q]` toward a need that asks nothing). -/
theorem VwN.unsure {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS}
    (hn : ∀ e ∈ laz.ents, flattenNeed e.sure.ned = []) (h : VwN sa sb (ofSure laz.sure) th nex) :
    VwN sa sb laz th nex := by
  have hA : ∀ F, FlightApart sa (ofSure laz.sure) F := fun F q hq => by cases hq
  have hE : ∀ F, viewE (laz.ents ++ F) sa = viewE F sa := fun F => viewE_noFill hn
  have hsub : ∀ r, r ∈ lazyRegs (ofSure laz.sure) → r ∈ lazyRegs laz := fun r hr =>
    mem_lazyRegs.2 (Or.inl (by rw [lazyRegs_ofSure] at hr; exact hr))
  refine ⟨fun F hF _ => ?_, fun F X hF _ hFr hX hND hNS => ?_, fun F hF _ hFr h0 => ?_⟩
  · have a := h.live F hF (hA F)
    show LiveRel (viewE (laz.ents ++ F) sa) _ _ _ _ _
    rw [hE]
    exact a
  · rw [hE] at hND hNS
    exact h.arg F X hF (hA F) hFr (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (hsub r hm)⟩) hND hNS
  · rw [hE] at h0
    exact h.src F hF (hA F) (fun e he r hr => ⟨(hFr e he r hr).1, fun hm => (hFr e he r hr).2 (hsub r hm)⟩) h0

/-! ## 5. The base state with `re-gen` set back -/

/-- **The clauses toward a goal with a need, from a base state with the same view and `re-gen` not below**
(`re-gen` set back before the call: `PostN1.rew_base`).  The twin of `VwF.base`. -/
theorem VwN.rewBase {sa sa' sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS}
    (h : VwN sa' sb laz th nex) (hbl : sa'.g.blocks = sa.g.blocks) (hc : sa'.g.cond = sa.g.cond)
    (hso : sa'.soft = sa.soft) (hsp : sa'.sofp = sa.sofp) (hbo : sa'.g.bo = sa.g.bo)
    (hre : sa.g.re ≤ sa'.g.re) : VwN sa sb laz th nex := by
  have hV : ∀ ents, viewE ents sa' = viewE ents sa := fun ents => viewE_eq hbl hc hso hsp
  have hF' : ∀ F, FlightOK sa F → FlightOK sa' F := fun F hF e he => by rw [hbo]; exact hF e he
  have hA' : ∀ F, FlightApart sa laz F → FlightApart sa' laz F := fun F hA q hq hs =>
    hA q hq (by rw [← hsp]; exact hs)
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F hF hA hFr h0 => ?_⟩
  · have a := h.live F (hF' F hF) (hA' F hA)
    rw [hV] at a
    exact a
  · exact h.arg F X (hF' F hF) (hA' F hA) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, (hX r hr).2⟩) (by rw [hV]; exact hND)
      (by rw [hV]; exact hNS)
  · exact h.src F (hF' F hF) (hA' F hA)
      (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr).1 hre, (hFr e he r hr).2⟩)
      (by rw [hV]; exact SrcNDv.eq hc hso h0)

/-! ## 6. Fewer entries in the view -/

/-- **A view with fewer entries**: the same labels, the same terminators, no more definitions. -/
theorem viewE_dropEnts (ents F : List (LazyEnt LS)) (s : GenSf TM) {k : Nat} {b' : Blob}
    (hb' : viewE F s k = some b') :
    ∃ b, viewE (ents ++ F) s k = some b ∧ b.fin = b'.fin ∧ ∀ r ∈ blockDefs b', r ∈ blockDefs b := by
  by_cases hk : k = 0
  · rw [hk, viewE_zero] at hb'; cases hb'
  · rw [viewE_ne F s hk] at hb'
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hb'; cases hb'
    | some b0 =>
      rw [hraw] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb'
      subst hb'
      refine ⟨⟨b0.par.map (unproxy s.g.cond),
        fillOps (entOwnL (ents ++ F) s k) ++ (b0.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL (ents ++ F) s k), renFin (unproxy s.g.cond) b0.fin⟩,
        by rw [viewE_ne (ents ++ F) s hk, hraw]; rfl, rfl, ?_⟩
      exact (blk_sandwich (par := b0.par.map (unproxy s.g.cond))
        (P := fillOps (entOwnL F s k)) (P' := fillOps (entOwnL (ents ++ F) s k))
        (B := (b0.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)))
        (Q := fillOps (entSoftL F s k)) (Q' := fillOps (entSoftL (ents ++ F) s k))
        (fin := renFin (unproxy s.g.cond) b0.fin) (fun op h => fillOps_reads h) (fun op h => fillOps_reads h)
        (by
          simp only [fillOps_dst]
          intro r hr
          obtain ⟨e, he, h⟩ := mem_entOwnL.1 hr
          exact mem_entOwnL.2 ⟨e, List.mem_append_right _ he, h⟩)
        (by
          simp only [fillOps_dst]
          intro r hr
          obtain ⟨e, he, h⟩ := mem_entSoftL.1 hr
          exact Or.inr (Or.inr (mem_entSoftL.2 ⟨e, List.mem_append_right _ he, h⟩)))).1

theorem gFrom_dropEnts {ents F : List (LazyEnt LS)} {s : GenSf TM} {x z : Nat} (h : GFrom (viewE F s) x z) :
    GFrom (viewE (ents ++ F) s) x z :=
  gFrom_congr (fun k b' hk => by
    obtain ⟨b, hb, hf, _⟩ := viewE_dropEnts ents F s hk
    exact ⟨b, hb, fun j hj => ⟨j, by rw [hf]; exact hj, rfl⟩⟩) h

theorem DefB.dropEnts {ents F : List (LazyEnt LS)} {s : GenSf TM} {x r : Nat} (h : DefB (viewE F s) x r) :
    DefB (viewE (ents ++ F) s) x r := by
  obtain ⟨z, bz, hg, hz, hr⟩ := h
  obtain ⟨b, hb, _, hd⟩ := viewE_dropEnts ents F s hz
  exact ⟨z, b, gFrom_dropEnts hg, hb, hd r hr⟩

/-- (ARG-ND) of a view is (ARG-ND) of the view with fewer entries: the same jumps, fewer definitions. -/
theorem ArgND.dropEnts {ents F : List (LazyEnt LS)} {s : GenSf TM} (h : ArgND (viewE (ents ++ F) s)) :
    ArgND (viewE F s) := by
  intro y b' j hb' hj r hr hd
  obtain ⟨b, hb, hf, _⟩ := viewE_dropEnts ents F s hb'
  exact h y b j hb (by rw [hf]; exact hj) r hr hd.dropEnts

/-- (SRC-ND) of a view is (SRC-ND) of the view with fewer entries. -/
theorem SrcNDv.dropEnts {ents F : List (LazyEnt LS)} {s : GenSf TM} (h : SrcNDv (viewE (ents ++ F) s) s) :
    SrcNDv (viewE F s) s :=
  fun o c hc q hq hd => h o c hc q hq hd.dropEnts

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Lazy

/-- A goal with a need is a goal with the sure part of the need alone. -/
theorem GoalN.sureOnly {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) :
    GoalN s (ofSure laz.sure) th :=
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure laz.sure) whole → False := fun hx => by cases hx
  have hsub : ∀ {r : Nat}, r ∈ lazyRegs (ofSure laz.sure) → r ∈ lazyRegs laz := fun hr =>
    mem_lazyRegs.2 (Or.inl (by rw [lazyRegs_ofSure] at hr; exact hr))
  ⟨hG.th_args, hG.th_blk, hG.th_soft, fun x hx => (noE hx).elim, fun x hx => hG.regs x (hsub hx),
    by
      have := hG.nodup
      rw [lazyRegs_eq] at this
      rw [lazyRegs_ofSure]
      exact (List.nodup_append.1 this).1,
    fun x hx => hG.ncond x (hsub hx), fun x hx => hG.once x (hsub hx),
    ⟨fun h => hG.own.th h, fun x hx => (noE hx).elim⟩,
    ⟨hG.cel.thC, fun x hx => (noE hx).elim, fun x hx => (noE hx).elim⟩⟩

/-- The entries of a need that asks nothing name no register. -/
theorem noneEq_noFill {laz : Lazy LS} (hn : noneEquivalentL laz = true) :
    ∀ e ∈ laz.ents, flattenNeed e.sure.ned = [] := by
  intro e he
  unfold noneEquivalentL at hn
  simp only [Bool.and_eq_true, List.all_eq_true] at hn
  have h := hn.2 e he
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1]
  rfl

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.VwF.same
#print axioms Formalization.SkaModel.Total.VwN.viewEq
#print axioms Formalization.SkaModel.Total.viewE_entsEq
#print axioms Formalization.SkaModel.Total.VwN.unsure
#print axioms Formalization.SkaModel.Total.VwN.rewBase
#print axioms Formalization.SkaModel.RunSpec.GoalN.sureOnly
#print axioms Formalization.SkaModel.Total.ArgND.dropEnts
#print axioms Formalization.SkaModel.Total.SrcNDv.dropEnts
