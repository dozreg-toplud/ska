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
* `viewE_dropEnts`, `ArgND.dropEnts`, `SrcNDv.dropEnts` (a view with fewer entries); **`VwF.emit0`** (`VwF.emit`
  without `bo-gen ≠ 0`: the case is written out in section 7), `VwF.finBlock`, `VwF.bom`, `VwF.immDon`,
  **`VwN.emitEnd`**, `VwN.bom` (`+emit` at the leaf steps), `flatHeads_pickT`.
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
  refine ⟨fun F _ => ?_, fun F X _ _ _ hND hNS => ?_, fun F X _ _ _ h0 hS => ?_⟩
  · show LiveRel (viewE F s) (viewE F s') H [] [t.there] []
    exact LiveRel.sameView (hV _) (fun h' hh' => by rw [List.mem_singleton.1 hh']; exact ht)
      (fun _ h => by cases h)
  · show ArgND (viewE F s') ∧ ArgNS (viewE F s') t.there X
    rw [hV]
    exact ⟨hND, hNS _ ht⟩
  · refine ⟨⟨?_, SrcAp.eq hc hso hsp h0.2⟩, ?_, EntFar.nil _ _ _⟩
    · show SrcNDv (viewE F s') s'
      rw [hV]
      exact SrcNDv.eq hc hso h0.1
    · show SrcNS (viewE F s') s' t.there X
      rw [hV]
      exact SrcNS.eq hc hso (hS _ ht)

/-! ## 2. A goal with a need, the view the same under another list of entries -/

/-- **A step toward `[%next laz th]` whose view behind is the view before** (for every list of entries in flight
that the law admits), handing back the goal's target with the registers of the goal's sure need. -/
theorem VwN.viewEq {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS}
    (hth : nex.th.there = th.there) (hsu : flattenNeed nex.laz.sure.ned = flattenNeed laz.sure.ned)
    (hc : sb.g.cond = sa.g.cond) (hso : sb.soft = sa.soft)
    (hV : ∀ F, FlightOK sa F → FlightApart sa laz F →
      viewE (nex.laz.ents ++ F) sb = viewE (laz.ents ++ F) sa ∧
        (SrcAp (laz.ents ++ F) sa → SrcAp (nex.laz.ents ++ F) sb))
    (hS : ∀ F, FlightOK sa F → FlightApart sa laz F → EntFar (viewE (laz.ents ++ F) sa) sa laz.ents th.there →
      EntFar (viewE (nex.laz.ents ++ F) sb) sb nex.laz.ents nex.th.there) : VwN sa sb laz th nex := by
  refine ⟨fun F hF hA => ?_, fun F X hF hA _ _ hND hNS => ?_, fun F X hF hA _ _ h0 => ?_⟩
  · have e := (hV F hF hA).1
    exact LiveRel.same (fun k r h => by rw [e] at h; exact h)
      (fun h' hh' => by rw [List.mem_singleton.1 hh', hth]; exact List.mem_singleton.2 rfl)
      (fun r hr => by rw [hsu]; exact hr)
  · show ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)
    rw [(hV F hF hA).1, hth, hsu]
    exact ⟨hND, hNS⟩
  · refine ⟨⟨?_, (hV F hF hA).2 h0.1.2⟩, ?_, hS F hF hA h0.2.2⟩
    · show SrcNDv (viewE (nex.laz.ents ++ F) sb) sb
      rw [(hV F hF hA).1]
      exact SrcNDv.eq hc hso h0.1.1
    · show SrcNS (viewE (nex.laz.ents ++ F) sb) sb nex.th.there (flattenNeed nex.laz.sure.ned ++ X)
      rw [(hV F hF hA).1, hth, hsu]
      exact SrcNS.eq hc hso h0.2.1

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

/-- **(SRC-AP) of two lists of entries with the same fills at the end of every head block** (the twin of
`viewE_entsEq`, 2026-12-23, ruling (P1)): the proxies and the calls are the same. -/
theorem SrcAp.entsEq {ents ents' F : List (LazyEnt LS)} {s s' : GenSf TM}
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hsoft : ∀ k, ents'.flatMap (softF s' k) = ents.flatMap (softF s k))
    (hF : ∀ e ∈ F, softHome s' e.o = softHome s e.o) (h : SrcAp (ents ++ F) s) : SrcAp (ents' ++ F) s' := by
  refine ⟨?_, h.2.eq hc hso⟩
  have h := h.1
  intro o c hc' q hq e' he' hh hm
  rw [hso] at hc'
  rw [hc] at hm
  rcases List.mem_append.1 he' with he | he
  · have hx : unproxy s.g.cond q.1 ∈ ents'.flatMap (softF s' c.head) :=
      List.mem_flatMap.2 ⟨e', he, by unfold softF; rw [hh]; simpa using hm⟩
    rw [hsoft] at hx
    obtain ⟨e, he0, hx0⟩ := List.mem_flatMap.1 hx
    unfold softF at hx0
    by_cases hb : (softHome s e.o == some c.head) = true
    · rw [if_pos hb] at hx0
      exact h o c hc' q hq e (List.mem_append_left _ he0) (by simpa using hb) hx0
    · rw [if_neg hb] at hx0
      cases hx0
  · exact h o c hc' q hq e' (List.mem_append_right _ he) (by rw [← hF e' he]; exact hh) hm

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
  refine ⟨fun F hF _ => ?_, fun F X hF _ hFr hX hND hNS => ?_, fun F X hF _ hFr hX h0 => ?_⟩
  · have a := h.live F hF (hA F)
    show LiveRel (viewE (laz.ents ++ F) sa) _ _ _ _ _
    rw [hE]
    exact a
  · rw [hE] at hND hNS
    exact h.arg F X hF (hA F) hFr (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (hsub r hm)⟩) hND hNS
  · obtain ⟨⟨p1, p2⟩, p3, _⟩ := h0
    rw [hE] at p1 p3
    exact h.src F X hF (hA F) (fun e he r hr => ⟨(hFr e he r hr).1, fun hm => (hFr e he r hr).2 (hsub r hm)⟩)
      (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (hsub r hm)⟩)
      ⟨⟨p1, p2.mono (fun e he => List.mem_append_right _ he)⟩, p3, EntFar.nil _ _ _⟩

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
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F X hF hA hFr hX h0 => ?_⟩
  · have a := h.live F (hF' F hF) (hA' F hA)
    rw [hV] at a
    exact a
  · exact h.arg F X (hF' F hF) (hA' F hA) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, (hX r hr).2⟩) (by rw [hV]; exact hND)
      (by rw [hV]; exact hNS)
  · exact h.src F X (hF' F hF) (hA' F hA)
      (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr).1 hre, (hFr e he r hr).2⟩)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, (hX r hr).2⟩)
      (SrcSide.eq hbl hc hso hsp h0)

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

/-! ## 7. `+emit` at the leaf steps

`VwF.emit` of `RunVwComb.lean` asks `bo-gen ≠ 0`.  Toward `%next` and `%pick` a target below `bo-gen` gives it;
toward `%done` nothing does.  THE CASE `bo-gen = 0`: the state has no block (`StOK.lab`: every label is below
`bo-gen`), the new block is put at the label 0, and the view shows no block at the label 0 (`noZero`: the block 0
of `preViewN` is the fill block of the need handed back, not a block of the state).  So the view behind shows no
block at all, and the three clauses hold with nothing to check: nothing is live anywhere, no jump exists, and no
soft call is open (the block of a bond is a block).  `VwF.emit0` is `VwF.emit` without the hypothesis. -/

theorem Live.some {G : BG} {o r : Nat} (h : Live G o r) : ∃ b, G o = some b := by
  cases h with
  | read hb _ _ _ => exact ⟨_, hb⟩
  | edge hb _ _ _ => exact ⟨_, hb⟩

/-- **`VwF.emit` without `bo-gen ≠ 0`.** -/
theorem VwF.emit0 {s1 s0 : GenSf TM} {b : Blob} {surN : Sure LS} {H : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0)
    (hself : ∀ t ∈ finTargets b.fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ flattenNeed surN.ned)
    (htgt : ∀ t ∈ finTargets b.fin, t ∈ H) :
    VwF s1 (emitS s0 b) H ⟨ofSure surN, jmp0 s0.g.bo⟩ := by
  by_cases h0 : s0.g.bo = 0
  · have hnone : ∀ (E : List (LazyEnt LS)) (k : Nat), viewE E (emitS s0 b) k = none := by
      intro E k
      by_cases hk : k = 0
      · rw [hk, viewE_zero]
      · rw [viewE_emitS_old E s0 b (by rw [h0]; exact hk)]
        cases hv : viewE E s0 k with
        | none => rfl
        | some bv =>
          obtain ⟨b0, hb0, _⟩ := viewE_viewOf E s0 hv
          have := (hok0.lab k b0 hb0).1
          omega
    refine ⟨fun F _ => ?_, fun F X _ _ _ _ _ => ⟨?_, ?_⟩, fun F X _ _ _ _ _ => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · intro h' _ r hr
      obtain ⟨bb, hbb⟩ := hr.some
      rw [hnone] at hbb
      cases hbb
    · intro y b' j hb'
      rw [hnone] at hb'
      cases hb'
    · intro y b' j hb'
      rw [hnone] at hb'
      cases hb'
    · intro o c hc'
      have hc0 : HoonMap.get s0.soft o = some c := hc'
      have := hok0.key_lt hc0
      omega
    · refine ⟨?_, ?_⟩ <;> intro o c hc' <;>
        (have hc0 : HoonMap.get s0.soft o = some c := hc'; have := hok0.key_lt hc0; omega)
    · intro o c hc'
      have hc0 : HoonMap.get s0.soft o = some c := hc'
      have := hok0.key_lt hc0
      omega
    · intro e he p hp
      have hp0 : HoonMap.get s0.sofp e.o = some p := hp
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok0.sofp e.o p hp0)
      have := hok0.key_lt hc0
      omega
  · exact VwF.emit hbl hc hso hsp hbo hok0 h0 hself hargs hread htgt

theorem readAt_nilBody {par : List Nat} {fin : Termin} {i r : Nat} (h : ReadAt ⟨par, [], fin⟩ i r) :
    r ∈ finRegs fin := by
  rcases readAt_iff.1 h with ⟨op, hop, _⟩ | ⟨_, h⟩
  · simp at hop
  · exact h

/-- **The block of a terminator alone toward a flat goal** (`+simple-next`: `[~ ~ %don r]`, `[~ ~ %brn r z o]`;
`+bomb`): the registers it reads, read through the proxies, are of the need handed back. -/
theorem VwF.finBlock {s1 s0 : GenSf TM} {fin : Termin} {surN : Sure LS} {H : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0)
    (hself : ∀ t ∈ finTargets fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps fin, j.args = [])
    (hreads : ∀ x ∈ finRegs fin, unproxy s0.g.cond x ∈ flattenNeed surN.ned)
    (htgt : ∀ t ∈ finTargets fin, t ∈ H) :
    VwF s1 (emitS s0 ⟨[], [], fin⟩) H ⟨ofSure surN, jmp0 s0.g.bo⟩ :=
  VwF.emit0 hbl hc hso hsp hbo hok0 hself hargs (fun i r hr _ _ => by
    have h' : r ∈ finRegs (renFin (unproxy s0.g.cond) fin) := readAt_nilBody hr
    rw [finRegs_renFin] at h'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
    exact hreads y hy) htgt

/-- **The block of `+bomb` toward a flat goal.** -/
theorem VwF.bom {s1 s0 : GenSf TM} {H : List Nat} (miss : Option Nat)
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) :
    VwF s1 (emitS s0 ⟨[], [], Termin.bom miss⟩) H ⟨ofSure Sure.bunt, jmp0 s0.g.bo⟩ :=
  VwF.finBlock hbl hc hso hsp hbo hok0 (by intro t ht; simp [finTargets] at ht)
    (by intro j hj; simp [getJmps] at hj) (by intro x hx; simp [finRegs] at hx)
    (by intro t ht; simp [finTargets] at ht)

/-- **The block `[~ [%imm k r]~ %don r]` of `[%1 k]` toward `%done`**: it reads `r` behind its own definition. -/
theorem VwF.immDon {s1 s0 : GenSf TM} {H : List Nat} (k : Noun) (r : Nat)
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) :
    VwF s1 (emitS s0 ⟨[], [Pole.imm k r], Termin.don r⟩) H ⟨ofSure Sure.bunt, jmp0 s0.g.bo⟩ := by
  have hbl' : renBlob (unproxy s0.g.cond) ⟨[], [Pole.imm k r], Termin.don r⟩ =
      ⟨[], [Pole.imm k (unproxy s0.g.cond r)], Termin.don (unproxy s0.g.cond r)⟩ := rfl
  refine VwF.emit0 hbl hc hso hsp hbo hok0 (by intro t ht; simp [finTargets] at ht)
    (by intro j hj; simp [getJmps] at hj) ?_ (by intro t ht; simp [finTargets] at ht)
  rw [hbl']
  intro i x hr _ hnd
  rcases readAt_iff.1 hr with ⟨op, hop, h⟩ | ⟨hi, h⟩
  · rcases i with _ | i
    · simp at hop
      subst hop
      simp [aliasReads, aliasDst, Opt.poleRegs] at h
    · simp at hop
  · simp [finRegs] at h
    subst h
    simp at hi
    subst hi
    simp [aliasDst] at hnd

/-- **`+emit` of one block that jumps nowhere toward a goal WITH entries, handing back a sure need at the new
block** (`+bomb` at `[%0 0]` toward `%next`): the entries of the goal leave the view (fewer definitions, the same
jumps: `ArgND.dropEnts`, `SrcNDv.dropEnts`), and what is live at the new block is what it reads. -/
theorem VwN.emitEnd {s1 s0 : GenSf TM} {b : Blob} {laz : Lazy LS} {surN : Sure LS} {th : Jmp}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hfin : finTargets b.fin = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ flattenNeed surN.ned) :
    VwN s1 (emitS s0 b) laz th ⟨ofSure surN, jmp0 s0.g.bo⟩ := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := []) (gs := []) (sr := flattenNeed surN.ned) hbl hc hso hsp hbo hok0 h0 hF
      (fun t ht => by rw [hfin] at ht; cases ht)
      (fun j hj => by have := getJmps_tgtV hj; rw [hfin] at this; cases this) hread
      (fun t ht => by rw [hfin] at ht; cases ht) (fun r hr => by cases hr)
  refine ⟨fun F hF _ => ?_, fun F X hF _ _ _ hND _ => ⟨(K F hF).2.1 hND.dropEnts, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ _ hS => ⟨(K F hF).2.2.2.1
      ⟨hS.1.1.dropEnts, hS.1.2.mono (fun e he => List.mem_append_right _ he)⟩, (K F hF).2.2.2.2 _ _⟩⟩
  show LiveRel _ (viewE F (emitS s0 b)) _ _ [s0.g.bo] (flattenNeed surN.ned)
  intro h' hh' r hr
  rcases (K F hF).1 h' hh' r hr with h | ⟨_, h, hh, _⟩
  · exact Or.inl h
  · cases hh

/-- **The block of `+bomb` toward a goal with a need.** -/
theorem VwN.bom {s1 s0 : GenSf TM} {laz : Lazy LS} {th : Jmp} (miss : Option Nat)
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0) :
    VwN s1 (emitS s0 ⟨[], [], Termin.bom miss⟩) laz th ⟨ofSure Sure.bunt, jmp0 s0.g.bo⟩ :=
  VwN.emitEnd hbl hc hso hsp hbo hok0 h0 rfl (fun i r hr _ _ => by
    have h' : r ∈ finRegs (renFin (unproxy s0.g.cond) (Termin.bom miss)) := readAt_nilBody hr
    simp [renFin, finRegs] at h')

/-! ## 8. The block of `[%4 p]` toward a flat goal -/

/-- **The block `[~ [%inc a pro]~ fin]` of `[%4 p]` toward a flat goal** (`%done`: `fin` is `[%don pro]`; `%pick`:
`fin` is `[%brn pro z o]`): the terminator reads `pro` alone, behind its definition, so the block reads the new
register `a` alone, which is the need it hands back. -/
theorem VwF.incFin {s1 s0 : GenSf TM} {a pro : Nat} {fin : Termin} {H : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0)
    (hac : HoonMap.get s0.g.cond a = none) (hpc : HoonMap.get s0.g.cond pro = none) (hne : a ≠ pro)
    (hself : ∀ t ∈ finTargets fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps fin, j.args = [])
    (hfr : ∀ x ∈ finRegs fin, x = pro) (htgt : ∀ t ∈ finTargets fin, t ∈ H) :
    VwF s1 (emitS s0 ⟨[], [Pole.inc a pro], fin⟩) H ⟨ofSure (lazyReg a), jmp0 s0.g.bo⟩ := by
  have hup : unproxy s0.g.cond pro = pro := by simp [unproxy, hpc]
  have hur : unproxy s0.g.cond a = a := by simp [unproxy, hac]
  have hbl' : renBlob (unproxy s0.g.cond) ⟨[], [Pole.inc a pro], fin⟩ =
      ⟨[], [Pole.inc a pro], renFin (unproxy s0.g.cond) fin⟩ := by
    simp only [renBlob, renPole, List.map_cons, List.map_nil, hup, hur]
  refine VwF.emit0 hbl hc hso hsp hbo hok0 hself hargs ?_ htgt
  rw [hbl']
  intro i r hr _ hnd
  rcases readAt_iff.1 hr with ⟨op, hop, h⟩ | ⟨hi, h⟩
  · rcases i with _ | i
    · simp at hop
      subst hop
      simp [aliasReads, aliasDst, Opt.poleRegs, List.erase_cons, hne] at h
      simp [lazyReg, flattenNeed, h]
    · simp at hop
  · rw [finRegs_renFin] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    have e : unproxy s0.g.cond y = pro := by rw [hfr y hy, hup]
    rw [e] at hnd
    simp at hi
    subst hi
    simp [aliasDst] at hnd

/-! ## 9. An extension that hands back heads and no need

`%done` is compiled as `%pick` toward two new blocks (`Post.after_ext`): the extension that puts the two blocks
hands back two HEADS and no need, so it is no call, and `VwF` does not state it.  `VwH sa sb H H'` is the three
texts for such a step, from the heads `H` to the heads `H'`, with no sure register on either side; `VwH.then`
puts it in front of a call toward a flat goal with the heads `H'`. -/

/-- **The three view clauses of an extension from the heads `H` to the heads `H'`.** -/
structure VwH (sa sb : GenSf TM) (H H' : List Nat) : Prop where
  live : ∀ F : List (LazyEnt LS), FlightOK sa F → LiveRel (viewE F sa) (viewE F sb) H [] H' []
  arg : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → ArgND (viewE F sa) →
    (∀ h ∈ H, ArgNS (viewE F sa) h X) → ArgND (viewE F sb) ∧ ∀ h' ∈ H', ArgNS (viewE F sb) h' X
  src : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → SrcNDv (viewE F sa) sa ∧ SrcAp F sa →
    (∀ h ∈ H, SrcNS (viewE F sa) sa h X) →
    (SrcNDv (viewE F sb) sb ∧ SrcAp F sb) ∧ ∀ h' ∈ H', SrcNS (viewE F sb) sb h' X

/-- **An extension, then a call toward a flat goal with the heads that the extension handed back.** -/
theorem VwH.then {sa s1 sb : GenSf TM} {H H1 : List Nat} {nex : NextL LS} (h1 : VwH sa s1 H H1)
    (h2 : VwF s1 sb H1 nex) (hbo : sa.g.bo ≤ s1.g.bo) (hre : sa.g.re ≤ s1.g.re) : VwF sa sb H nex := by
  have hF' : ∀ F, FlightOK sa F → FlightOK s1 F := fun F hF e he => Nat.lt_of_lt_of_le (hF e he) hbo
  refine ⟨fun F hF => (h1.live F hF).then (h2.live F (hF' F hF)), fun F X hF hFr hX hND hNS => ?_,
    fun F X hF hFr hX h0 hS => h2.src F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre) (h1.src F X hF h0 hS).1 (h1.src F X hF h0 hS).2⟩
  obtain ⟨a, b⟩ := h1.arg F X hF hND hNS
  exact h2.arg F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
    (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre) a b

theorem VwH.trans {sa s1 sb : GenSf TM} {H H1 H2 : List Nat} (h1 : VwH sa s1 H H1) (h2 : VwH s1 sb H1 H2)
    (hbo : sa.g.bo ≤ s1.g.bo) : VwH sa sb H H2 := by
  have hF' : ∀ F, FlightOK sa F → FlightOK s1 F := fun F hF e he => Nat.lt_of_lt_of_le (hF e he) hbo
  refine ⟨fun F hF => (h1.live F hF).then (h2.live F (hF' F hF)), fun F X hF hND hNS => ?_,
    fun F X hF h0 hS => h2.src F X (hF' F hF) (h1.src F X hF h0 hS).1 (h1.src F X hF h0 hS).2⟩
  obtain ⟨a, b⟩ := h1.arg F X hF hND hNS
  exact h2.arg F X (hF' F hF) a b

/-- Fewer heads handed back. -/
theorem VwH.heads {sa sb : GenSf TM} {H H1 H2 : List Nat} (h : VwH sa sb H H1) (hs : ∀ x ∈ H2, x ∈ H1) :
    VwH sa sb H H2 :=
  ⟨fun F hF h' hh' r hr => h.live F hF h' (hs h' hh') r hr,
    fun F X hF hND hNS => ⟨(h.arg F X hF hND hNS).1, fun h' hh' => (h.arg F X hF hND hNS).2 h' (hs h' hh')⟩,
    fun F X hF h0 hS => ⟨(h.src F X hF h0 hS).1, fun h' hh' => (h.src F X hF h0 hS).2 h' (hs h' hh')⟩⟩

/-- The case `bo-gen = 0` of section 7: behind `+emit` the view shows no block. -/
theorem viewE_emitS_none {s0 : GenSf TM} (b : Blob) (hok0 : StOK s0) (h0 : s0.g.bo = 0)
    (E : List (LazyEnt LS)) (k : Nat) : viewE E (emitS s0 b) k = none := by
  by_cases hk : k = 0
  · rw [hk, viewE_zero]
  · rw [viewE_emitS_old E s0 b (by rw [h0]; exact hk)]
    cases hv : viewE E s0 k with
    | none => rfl
    | some bv =>
      obtain ⟨b0, hb0, _⟩ := viewE_viewOf E s0 hv
      have := (hok0.lab k b0 hb0).1
      omega

/-- The view behind `+emit`, block by block (the text `hG'` of `vw_emit`). -/
theorem viewE_emitS_if {s0 : GenSf TM} (b : Blob) {F : List (LazyEnt LS)} (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hF0 : FlightOK s0 F) (k : Nat) :
    viewE F (emitS s0 b) k = if k = s0.g.bo then some (renBlob (unproxy s0.g.cond) b) else viewE F s0 k := by
  have hhead : ∀ o c, HoonMap.get s0.soft o = some c → c.head ≠ s0.g.bo := fun o c hc' => by
    obtain ⟨bh, hbh, _, _⟩ := (hok0.dom.shape o c hc').head
    exact Nat.ne_of_lt (hok0.lab _ _ hbh).1
  by_cases hk : k = s0.g.bo
  · rw [if_pos hk, hk]
    exact viewE_emitS_new F s0 b h0 (entOwn_nil (fun e he => Nat.ne_of_lt (hF0 e he))) (entSoft_nil hhead)
      (reqOps_nil hhead)
  · rw [if_neg hk, viewE_emitS_old F s0 b hk]

/-- No block of the view jumps to `bo-gen`. -/
theorem viewE_noJmpBo {s0 : GenSf TM} {F : List (LazyEnt LS)} (hok0 : StOK s0) :
    ∀ y b0 j, viewE F s0 y = some b0 → j ∈ getJmps b0.fin → j.there ≠ s0.g.bo := by
  intro y b0 j hy hj
  obtain ⟨br, hbr, hjj⟩ := viewE_viewOf F s0 hy
  exact Nat.ne_of_lt ((hok0.lab _ _ hbr).2 _ (hjj j hj))

/-- **`+emit` of one block that jumps nowhere and reads nothing before it defines it, as an extension**: the
new label is one more head; the old heads stay heads (what is live at an old block and the jumps that reach it
are unchanged, `Live.emitS_old`, `ArgNS.emit_old`). -/
theorem VwH.emitKeep {s1 s0 : GenSf TM} {b : Blob} {H : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (hfin : finTargets b.fin = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → False)
    (hH : ∀ h ∈ H, h < s0.g.bo) : VwH s1 (emitS s0 b) H (s0.g.bo :: H) := by
  by_cases h0 : s0.g.bo = 0
  · have hnone := viewE_emitS_none b hok0 h0
    refine ⟨fun F _ => ?_, fun F X _ _ _ => ⟨?_, fun h' _ => ?_⟩, fun F X _ _ _ => ⟨⟨?_, ?_⟩, fun h' _ => ?_⟩⟩
    · intro h' _ r hr
      obtain ⟨bb, hbb⟩ := hr.some
      rw [hnone] at hbb
      cases hbb
    · intro y b' j hb'
      rw [hnone] at hb'
      cases hb'
    · intro y b' j hb'
      rw [hnone] at hb'
      cases hb'
    · intro o c hc'
      have hc0 : HoonMap.get s0.soft o = some c := hc'
      have := hok0.key_lt hc0
      omega
    · refine ⟨?_, ?_⟩ <;> intro o c hc' <;>
        (have hc0 : HoonMap.get s0.soft o = some c := hc'; have := hok0.key_lt hc0; omega)
    · intro o c hc'
      have hc0 : HoonMap.get s0.soft o = some c := hc'
      have := hok0.key_lt hc0
      omega
  · have hV : ∀ ents, viewE ents s0 = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
    have hnj : ∀ j ∈ getJmps b.fin, False := fun j hj => by
      have := getJmps_tgtV hj
      rw [hfin] at this
      cases this
    have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
      vw_emit (b := b) (H := []) (gs := []) (sr := []) hbl hc hso hsp hbo hok0 h0 hF
        (fun t ht => by rw [hfin] at ht; cases ht) (fun j hj => (hnj j hj).elim)
        (fun i r hr hp hd => (hread i r hr hp hd).elim)
        (fun t ht => by rw [hfin] at ht; cases ht) (fun r hr => by cases hr)
    refine ⟨fun F hF => ?_, fun F X hF hND hNS => ⟨(K F hF).2.1 hND, fun h' hh' => ?_⟩,
      fun F X hF hP hS => ⟨(K F hF).2.2.2.1 hP, fun h' hh' => ?_⟩⟩
    · intro h' hh' r hr
      rcases List.mem_cons.1 hh' with e | hm
      · subst e
        rcases (K F hF).1 _ (List.mem_singleton.2 rfl) r hr with h | ⟨_, x, hx, _⟩
        · cases h
        · cases hx
      · have hl := (Live.emitS_old (ents := F) (b := b) hok0.lab (hH h' hm)).1 hr
        rw [hV] at hl
        exact Or.inr ⟨(fun hm' => by cases hm'), h', hm, hl⟩
    · rcases List.mem_cons.1 hh' with e | hm
      · rw [e]
        exact (K F hF).2.2.1 X
      · have hF0 : FlightOK s0 F := fun e he => by rw [hbo]; exact hF e he
        have a : ArgNS (viewE F s0) h' X := by rw [hV]; exact hNS h' hm
        exact ArgNS.emit_old a (viewE_emitS_if b hok0 h0 hF0) (viewE_noJmpBo hok0)
          (fun j hj => by have := renFin_tgt hj; rw [hfin] at this; cases this)
          (fun j hj => by have := renFin_tgt hj; rw [hfin] at this; cases this)
    · rcases List.mem_cons.1 hh' with e | hm
      · rw [e]
        exact ((K F hF).2.2.2.2 X []).1
      · have hF0 : FlightOK s0 F := fun e he => by rw [hbo]; exact hF e he
        intro o c hc' q hq hg
        have hc0 : HoonMap.get s0.soft o = some c := hc'
        have hg' := (gFrom_emit (viewE_emitS_if b hok0 h0 hF0) (viewE_noJmpBo hok0) hg
          (Nat.ne_of_lt (hok0.key_lt hc0))).1
        rw [hV] at hg'
        have hc1 : HoonMap.get s1.soft o = some c := by rw [← hso]; exact hc0
        have hx := hS h' hm o c hc1 q hq hg'
        show unproxy s0.g.cond q.1 ∉ X
        rw [hc]
        exact hx

/-- The block `[~ [%imm k r]~ %don r]` reads nothing before it defines it. -/
theorem immDon_noRead (ren : Nat → Nat) (k : Noun) (r : Nat) :
    ∀ i x, ReadAt (renBlob ren ⟨[], [Pole.imm k r], Termin.don r⟩) i x →
      x ∉ (renBlob ren ⟨[], [Pole.imm k r], Termin.don r⟩).par →
      x ∉ ((renBlob ren ⟨[], [Pole.imm k r], Termin.don r⟩).body.take i).filterMap aliasDst → False := by
  have hbl' : renBlob ren ⟨[], [Pole.imm k r], Termin.don r⟩ =
      ⟨[], [Pole.imm k (ren r)], Termin.don (ren r)⟩ := rfl
  rw [hbl']
  intro i x hr _ hnd
  rcases readAt_iff.1 hr with ⟨op, hop, h⟩ | ⟨hi, h⟩
  · rcases i with _ | i
    · simp at hop
      subst hop
      simp [aliasReads, aliasDst, Opt.poleRegs] at h
    · simp at hop
  · simp [finRegs] at h
    subst h
    simp at hi
    subst hi
    simp [aliasDst] at hnd

/-- **The two blocks of `%done`** (Hoon lines 4173 to 4175: `[~ [%imm 0 r0]~ %don r0]`,
`[~ [%imm 1 r1]~ %don r1]`): an extension from no head to the two new labels. -/
theorem VwH.immDon2 {s1 s0 : GenSf TM} (k0 k1 : Noun) (r0 r1 : Nat)
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0)
    (hok1 : StOK (emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩)) :
    VwH s1 (emitS (emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩) ⟨[], [Pole.imm k1 r1], Termin.don r1⟩) []
      [s0.g.bo, s0.g.bo + 1] := by
  have A : VwH s1 (emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩) [] [s0.g.bo] :=
    VwH.emitKeep hbl hc hso hsp hbo hok0 rfl (immDon_noRead _ k0 r0) (fun h hh => by cases hh)
  have B : VwH (emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩)
      (emitS (emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩) ⟨[], [Pole.imm k1 r1], Termin.don r1⟩)
      [s0.g.bo] [s0.g.bo + 1, s0.g.bo] :=
    VwH.emitKeep (s1 := emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩)
      (s0 := emitS s0 ⟨[], [Pole.imm k0 r0], Termin.don r0⟩) rfl rfl rfl rfl rfl hok1 rfl
      (immDon_noRead _ k1 r1) (fun h hh => by
        rw [List.mem_singleton.1 hh]
        exact Nat.lt_succ_self _)
  exact (A.trans B (by rw [← hbo]; exact Nat.le_succ _)).heads (fun x hx => by
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact List.Mem.tail _ (List.Mem.head _)
    · rw [List.mem_singleton.1 hx]; exact List.Mem.head _)

/-! ## 10. One new block toward the goal's target that keeps the goal's entries -/

/-- The clauses toward an end state with the same view. -/
theorem VwN.endEq {sa sb sb' : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS} (h : VwN sa sb laz th nex)
    (hbl : sb'.g.blocks = sb.g.blocks) (hc : sb'.g.cond = sb.g.cond) (hso : sb'.soft = sb.soft)
    (hsp : sb'.sofp = sb.sofp) : VwN sa sb' laz th nex := by
  have hV : ∀ ents, viewE ents sb' = viewE ents sb := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_,
    fun F X hF hA hFr hX hS => SrcSide.eq hbl hc hso hsp (h.src F X hF hA hFr hX hS)⟩
  · have a := h.live F hF hA
    show LiveRel (viewE (laz.ents ++ F) sa) (viewE (nex.laz.ents ++ F) sb') [th.there]
      (flattenNeed laz.sure.ned) [nex.th.there] (flattenNeed nex.laz.sure.ned)
    rw [hV]
    exact a
  · have a := h.arg F X hF hA hFr hX hND hNS
    show ArgND (viewE (nex.laz.ents ++ F) sb') ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb') nex.th.there (flattenNeed nex.laz.sure.ned ++ X)
    rw [hV]
    exact a

/-- **`+emit` of one block toward the goal's target, handing back the goal's entries at the new block** with a
sure need `laz'.sure`: the entries of the goal stay in flight (the instance `F := laz.ents ++ F` of `vw_emit`);
every register that the block reads before it defines it is of the sure need handed back, and so is every
register of the goal's sure need that the block does not define. -/
theorem VwN.emitKeep {s1 s0 : GenSf TM} {b : Blob} {laz laz' : Lazy LS} {th : Jmp}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hE : ∀ e ∈ laz.ents, e.o < s1.g.bo) (hents : laz'.ents = laz.ents)
    (hself : ∀ t ∈ finTargets b.fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ flattenNeed laz'.sure.ned)
    (htgt : ∀ t ∈ finTargets b.fin, t = th.there)
    (hdef : ∀ r ∈ flattenNeed laz.sure.ned, r ∉ blockDefs (renBlob (unproxy s0.g.cond) b) →
      r ∈ flattenNeed laz'.sure.ned) :
    VwN s1 (emitS s0 b) laz th ⟨laz', jmp0 s0.g.bo⟩ := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := [th.there]) (gs := flattenNeed laz.sure.ned) (sr := flattenNeed laz'.sure.ned)
      (F := laz.ents ++ F) hbl hc hso hsp hbo hok0 h0
      (fun e he => (List.mem_append.1 he).elim (hE e) (hF e)) hself hargs hread
      (fun t ht => List.mem_singleton.2 (htgt t ht)) hdef
  refine ⟨fun F hF _ => ?_, fun F X hF _ _ _ hND _ => ?_, fun F X hF _ _ _ hS => ?_⟩
  · show LiveRel (viewE (laz.ents ++ F) s1) (viewE (laz'.ents ++ F) (emitS s0 b)) [th.there]
      (flattenNeed laz.sure.ned) [s0.g.bo] (flattenNeed laz'.sure.ned)
    rw [hents]
    exact (K F hF).1
  · show ArgND (viewE (laz'.ents ++ F) (emitS s0 b)) ∧
      ArgNS (viewE (laz'.ents ++ F) (emitS s0 b)) s0.g.bo (flattenNeed laz'.sure.ned ++ X)
    rw [hents]
    exact ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩
  · show SrcSide (emitS s0 b) laz'.ents F s0.g.bo (flattenNeed laz'.sure.ned ++ X)
    rw [hents]
    exact ⟨(K F hF).2.2.2.1 hS.1, (K F hF).2.2.2.2 _ _⟩

/-- **The block `[~ ~ %hop th]` in front of the goal's target** (`+past`, `+lazy-bound`): it reads nothing and
defines nothing, so the sure need handed back holds the goal's sure registers. -/
theorem VwN.hopKeep {s1 s0 : GenSf TM} {laz laz' : Lazy LS} {th : Jmp}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (ha : th.args = [])
    (ht : th.there < s0.g.bo) (hE : ∀ e ∈ laz.ents, e.o < s1.g.bo) (hents : laz'.ents = laz.ents)
    (hsub : ∀ r ∈ flattenNeed laz.sure.ned, r ∈ flattenNeed laz'.sure.ned) :
    VwN s1 (emitS s0 ⟨[], [], Termin.hop th⟩) laz th ⟨laz', jmp0 s0.g.bo⟩ := by
  refine VwN.emitKeep hbl hc hso hsp hbo hok0 (by omega) hE hents ?_ ?_ ?_ ?_ ?_
  · intro t ht'
    simp [finTargets] at ht'
    rw [ht']; exact ht
  · intro j hj
    simp [getJmps] at hj
    rw [hj]; exact ha
  · intro i r hr _ _
    have h' : r ∈ finRegs (renFin (unproxy s0.g.cond) (Termin.hop th)) := readAt_nilBody hr
    simp [renFin, finRegs, Opt.jmpRegs, renJmp, ha] at h'
  · intro t ht'
    simp [finTargets] at ht'
    exact ht'
  · intro r hr _
    exact hsub r hr

/-- A target of the goal `%pick` is a head of the goal. -/
theorem flatHeads_pickT {goal : CGoalL LS} {t : Nat} (h : PickT goal t) : t ∈ flatHeads goal := by
  cases goal with
  | pick z o =>
    rcases h with h | h
    · rw [h]; exact List.Mem.head _
    · rw [h]; exact List.Mem.tail _ (List.Mem.head _)
  | done => cases h
  | next laz th => cases h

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
#print axioms Formalization.SkaModel.Total.VwF.emit0
#print axioms Formalization.SkaModel.Total.VwF.finBlock
#print axioms Formalization.SkaModel.Total.VwF.immDon
#print axioms Formalization.SkaModel.Total.VwN.emitEnd
#print axioms Formalization.SkaModel.Total.VwF.incFin
#print axioms Formalization.SkaModel.Total.VwH.then
#print axioms Formalization.SkaModel.Total.VwH.immDon2
#print axioms Formalization.SkaModel.Total.VwN.endEq
#print axioms Formalization.SkaModel.Total.VwN.hopKeep
