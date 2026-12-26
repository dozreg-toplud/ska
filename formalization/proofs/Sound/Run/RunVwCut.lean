import proofs.Sound.Run.RunVwLiveCut
import proofs.Sound.Run.RunVwComb
import proofs.Sound.Run.RunVwHint
import proofs.Sound.Run.RunVwSix
import proofs.Sound.Run.RunMeetLax

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The cut of `+meet-lax` as a view law

`+meet-lax` (`meetLax`, `proofs/Model/Ska/CompLazyRun.lean`) meets a need `t` from a
`%lax` part.  Before its two `+meet`s it makes blocks (`cutG`, `meetLax_open` of `RunMeetLax.lean`): the block
`o` of the entry becomes a hop to a test of a proxy of the flag `g`, the test goes to one of two new blocks
(`bo-gen`, `bo-gen + 1`), both hop with the registers of their copy of `t` (`t0`, `t1`, new registers) to a join
(`bo-gen + 3`) whose parameters are the registers of `t`, and the join hops to a block (`bo-gen + 2`) that holds
what `o` held.

`cut_vw`: the three view clauses of that step alone, in the rider form: from the side with the one entry `e` at
`o` (need `t`) to the side with the two entries `e0`, `e1` at the two new blocks (needs `t0`, `t1`), the target
`tgt` and the sure registers `gS` (among them the flag `g`, which the test reads) the same.

* (LIVE-REL) is `Live.cut` of `RunVwLiveCut.lean` on the two views.
* (ARG-ND) is `ArgND.home` of `RunVwArg.lean`, the home of the five new blocks being `o`.  The two new jumps
  with arguments pass the new registers of `t0`, `t1` to the join; at or below the join only old registers are
  defined, because the way below the join does not come back to `o` (`StOK.acyc`), `CutV.freshND`.
* (ARG-NS) behind is empty: no block jumps to `tgt` behind either.
* (SRC-ND), (SRC-NS) by the homes (`DefB.home`, `gFrom_home`); (SRC-AP), (REQ-NP), (ENT-FAR): the two new entries
  are at blocks, and the one new proxy is a new register.

## The binder `htb`, and the label 0

* `htb : tgt < s.g.bo`.  The cut makes blocks at `bo-gen .. bo-gen + 4`; a target among them breaks (LIVE-REL)
  (at `tgt = bo-gen` the body that `o` held is live behind and was not before).
* `o ≠ 0` (the field `ho0` of the bundle `CutV`).  The view hides the label 0 (`viewE` is `noZero ..`: the label is
  the synthetic entry block of `preViewN`), and the cut moves the body and the terminator of `o` to `bo-gen + 2`,
  which the view shows.  The written refutation of the statement without it, by a hand-built state: a block at the
  label 0, `0 ↦ [~ ~ %hop [[r] k]]` with a tag, `k ↦ [[p] [%imm 0 r] ..]`, the entry at 0.  (ARG-ND) of the view
  before holds whatever the block 0 does; behind, `bo-gen + 2` passes `r` to `k`, which defines `r`.  `StOK` says that
  no block is at the label 0 (the field `zero`; in compiled code `bo-gen` starts at 1, "0 is reserved for the entry
  point"), so `cut_vw` derives it from `hok` and `hb`.

THE HEAD OF A SOFT CALL IS NEVER CUT: `htag` (the cut block has a tag, `copyTag` of `meetLax`) and
`CallShape.htag` (the head of an open call has none), so the view has no request op and no soft fill at `o`.

THE IMPORTS ARE ALL BELOW `RunSixLaw.lean`, which reads `cut_vw` (`lerf_at`): nothing of
`RunVwSplit.lean`, which is above it.  The two facts on the fills of an appended list that this file needs are
proved here again as private lemmas (`entOwnL_appC`, `entSoftL_appC`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.Opt (ReadAt)
open Lazy

/-! ## 1. Small facts on any state -/

private theorem entOwnL_appC (A B : List (LazyEnt LS)) (s : GenSf TM) (x : Nat) :
    entOwnL (A ++ B) s x = entOwnL A s x ++ entOwnL B s x := by
  show ((A ++ B).filter fun e => softHome s e.o == Option.none && e.o == x).flatMap
      (fun e => flattenNeed e.sure.ned) =
    (A.filter fun e => softHome s e.o == Option.none && e.o == x).flatMap (fun e => flattenNeed e.sure.ned) ++
      (B.filter fun e => softHome s e.o == Option.none && e.o == x).flatMap (fun e => flattenNeed e.sure.ned)
  rw [List.filter_append, List.flatMap_append]

private theorem entSoftL_appC (A B : List (LazyEnt LS)) (s : GenSf TM) (x : Nat) :
    entSoftL (A ++ B) s x = entSoftL A s x ++ entSoftL B s x := by
  show ((A ++ B).filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) =
    (A.filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) ++
      (B.filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned)
  rw [List.filter_append, List.flatMap_append]

/-- The fills of one entry at a block. -/
theorem entOwnL_oneK {s : GenSf TM} {e : LazyEnt LS} (k : Nat) (hs : softHome s e.o = none) :
    entOwnL [e] s k = if e.o = k then flattenNeed e.sure.ned else [] := by
  show ([e].filter fun e => softHome s e.o == Option.none && e.o == k).flatMap
    (fun e => flattenNeed e.sure.ned) = _
  by_cases h : e.o = k
  · rw [ite_eq_left h, List.filter_cons_of_pos (by
      show (softHome s e.o == Option.none && e.o == k) = true
      rw [hs, h]; simp)]
    simp
  · rw [ite_eq_right h, List.filter_cons_of_neg (by
      show ¬ ((softHome s e.o == Option.none && e.o == k) = true)
      simp [h])]
    rfl

/-- An entry at a block has no fill at the end of a head block. -/
theorem entSoftL_oneN {s : GenSf TM} {e : LazyEnt LS} (k : Nat) (hs : softHome s e.o = none) :
    entSoftL [e] s k = [] := by
  show ([e].filter fun e => softHome s e.o == some k).flatMap (fun e => flattenNeed e.sure.ned) = _
  rw [List.filter_cons_of_neg (by
    show ¬ ((softHome s e.o == some k) = true)
    rw [hs]; simp)]
  rfl

/-- The view at a label with a block, no request op and no soft fill: the fills of the entries at it, then the
block with proxies read as their bases. -/
theorem viewE_at {ents : List (LazyEnt LS)} {s : GenSf TM} {k : Nat} {b0 : Blob} {own : List Nat} (hk : k ≠ 0)
    (hraw : HoonMap.get s.g.blocks k = some b0) (hreq : reqOps s.soft k = [])
    (hown : entOwnL ents s k = own) (hsoft : entSoftL ents s k = []) :
    viewE ents s k = some ⟨b0.par.map (unproxy s.g.cond),
      fillOps own ++ b0.body.map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) b0.fin⟩ := by
  rw [viewE_ne ents s hk, hraw, hreq, hown, hsoft]
  simp [fillOps]

/-- A block of the view is at a label below `bo-gen`. -/
theorem viewE_lt {ents : List (LazyEnt LS)} {s : GenSf TM} (hok : StOK s) {k : Nat} {b : Blob}
    (h : viewE ents s k = some b) : k < s.g.bo := by
  obtain ⟨b0, hb0, _⟩ := viewE_viewOf _ _ h
  exact (hok.lab _ _ hb0).1

/-- A register that a jump of the view passes is below `re-gen`. -/
theorem viewE_arg_lt {ents : List (LazyEnt LS)} {s : GenSf TM} (hok : StOK s) {y : Nat} {b : Blob} {j : Jmp}
    (hb : viewE ents s y = some b) (hj : j ∈ getJmps b.fin) {r : Nat} (hr : some r ∈ j.args) : r < s.g.re := by
  obtain ⟨b0, hb0, hm⟩ := viewE_args_raw hb hj hr
  rw [finRegs_renFin] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  exact unproxy_lt hok (hok.uses _ b0 hb0 x (List.mem_append_right _ hx))

/-- A block of fills alone reads only at its end. -/
theorem readAt_fill {p l : List Nat} {fin : Termin} {i r : Nat} (h : ReadAt ⟨p, fillOps l, fin⟩ i r) :
    i = (fillOps l).length ∧ r ∈ finRegs fin := by
  rcases readAt_iff.1 h with ⟨op, hop, hr⟩ | h
  · rw [fillOps_reads (List.mem_of_getElem? hop)] at hr
    cases hr
  · exact h

theorem mem_defs_fill {l : List Nat} {B : List Pole} {fin : Termin} {r : Nat}
    (h : r ∈ l ∨ r ∈ B.filterMap aliasDst) : r ∈ blockDefs ⟨[], fillOps l ++ B, fin⟩ := by
  show r ∈ ([] : List Nat) ++ (fillOps l ++ B).filterMap aliasDst
  rw [List.nil_append, List.filterMap_append, fillOps_dst]
  exact List.mem_append.2 h

theorem defs_fill0 {l : List Nat} {fin : Termin} {r : Nat} (h : r ∈ blockDefs ⟨[], fillOps l, fin⟩) : r ∈ l := by
  have h1 : r ∈ (fillOps l).filterMap aliasDst := h
  rwa [fillOps_dst] at h1

/-- The home of a label behind the cut: the cut block for the new labels. -/
def cutHome (n o x : Nat) : Nat := if n ≤ x then o else x

theorem cutHome_lt {n o x : Nat} (h : x < n) : cutHome n o x = x := ite_eq_right (by omega)

theorem cutHome_ge {n o x : Nat} (h : n ≤ x) : cutHome n o x = o := ite_eq_left h

/-! ## 2. The cut -/

/-- The state behind the cut. -/
abbrev cutS (s : GenSf TM) (o : Nat) (b : Blob) (tag : List Nat) (g : Nat) (t t0 t1 : Need) (R : Nat) :
    GenSf TM := ⟨cutG s.g o b tag g t t0 t1 R, s.soft, s.sofp⟩

/-- What the view law of the cut uses of the state before and of the three entries. -/
structure CutV (s : GenSf TM) (o : Nat) (b : Blob) (tag : List Nat) (g : Nat) (t t0 t1 : Need) (R : Nat)
    (j0 : Jmp) (e e0 e1 : LazyEnt LS) : Prop where
  ok : StOK s
  ho : o < s.g.bo
  ho0 : o ≠ 0
  htag : HoonMap.get s.g.tags o = some tag
  hb : HoonMap.get s.g.blocks o = some b
  hpar : b.par = []
  hfin : b.fin = Termin.hop j0
  hR : s.g.re ≤ R
  ht : ∀ x ∈ flattenNeed t, x < s.g.re ∧ HoonMap.get s.g.cond x = none
  hfresh : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → s.g.re ≤ x ∧ x < R
  hsp : HoonMap.get s.sofp o = none
  he : e.o = o
  hen : e.sure.ned = t
  he0 : e0.o = s.g.bo
  hn0 : e0.sure.ned = t0
  he1 : e1.o = s.g.bo + 1
  hn1 : e1.sure.ned = t1

namespace CutV

variable {s : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat} {j0 : Jmp}
  {e e0 e1 : LazyEnt LS} {F : List (LazyEnt LS)}

local notation "sC" => cutS s o b tag g t t0 t1 R

/-! ### The proxies -/

theorem u_old (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {y : Nat} (hy : y < s.g.re) :
    unproxy (sC).g.cond y = unproxy s.g.cond y := by
  show unproxy (HoonMap.put s.g.cond R (g, tag)) y = _
  exact unproxy_put_ne _ _ _ _ _ (by have := C.hR; omega)

theorem u_R (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) : unproxy (sC).g.cond R = g := by
  show unproxy (HoonMap.put s.g.cond R (g, tag)) R = _
  exact unproxy_put_self _ _ _ _

theorem u_t (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {x : Nat} (hx : x ∈ flattenNeed t) :
    unproxy (sC).g.cond x = x := by
  rw [C.u_old (C.ht x hx).1]
  exact unproxy_noneK (C.ht x hx).2

theorem u_fresh (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {x : Nat}
    (hx : x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1) : unproxy (sC).g.cond x = x := by
  have h := C.hfresh x hx
  show unproxy (HoonMap.put s.g.cond R (g, tag)) x = _
  rw [unproxy_put_ne _ _ _ _ _ (by omega)]
  apply unproxy_noneK
  cases hc : HoonMap.get s.g.cond x with
  | none => rfl
  | some v =>
    have := (C.ok.cond x v hc).1
    omega

theorem mapfix (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (l : List Nat)
    (hl : ∀ x ∈ l, unproxy (sC).g.cond x = x) :
    (l.map some).map (Option.map (unproxy (sC).g.cond)) = l.map some := by
  rw [List.map_map]
  exact List.map_congr_left fun x hx => by simp [hl x hx]

/-! ### The entries -/

/-- No open call has its head at the cut block: the block has a tag. -/
theorem noHead (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) :
    ∀ o' c, HoonMap.get s.soft o' = some c → c.head ≠ o := by
  intro o' c hc h
  have h1 := (C.ok.dom.shape o' c hc).htag
  rw [h, C.htag] at h1
  cases h1

theorem noHeadNew (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {k : Nat} (hk : s.g.bo ≤ k) :
    ∀ o' c, HoonMap.get s.soft o' = some c → c.head ≠ k := by
  intro o' c hc h
  have := C.ok.head_lt hc
  omega

theorem hs (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) : softHome s e.o = none := by
  rw [C.he]; exact softHome_none_of C.hsp

theorem hs0 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) : softHome s e0.o = none := by
  rw [C.he0]; exact softHome_none_of (sofp_none_of_ge C.ok (Nat.le_refl _))

theorem hs1 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) : softHome s e1.o = none := by
  rw [C.he1]; exact softHome_none_of (sofp_none_of_ge C.ok (Nat.le_succ _))

theorem ownA (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (F : List (LazyEnt LS)) (k : Nat) :
    entOwnL ([e] ++ F) s k = (if e.o = k then flattenNeed e.sure.ned else []) ++ entOwnL F s k := by
  rw [entOwnL_appC, entOwnL_oneK k C.hs]

theorem ownB (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (F : List (LazyEnt LS)) (k : Nat) :
    entOwnL ([e0, e1] ++ F) sC k = (if e0.o = k then flattenNeed e0.sure.ned else []) ++
      ((if e1.o = k then flattenNeed e1.sure.ned else []) ++ entOwnL F s k) := by
  show entOwnL ([e0] ++ ([e1] ++ F)) s k = _
  rw [entOwnL_appC, entOwnL_appC, entOwnL_oneK k C.hs0, entOwnL_oneK k C.hs1]

theorem softA (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (F : List (LazyEnt LS)) (k : Nat) :
    entSoftL ([e] ++ F) s k = entSoftL F s k := by
  rw [entSoftL_appC, entSoftL_oneN k C.hs]
  rfl

theorem softB (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (F : List (LazyEnt LS)) (k : Nat) :
    entSoftL ([e0, e1] ++ F) sC k = entSoftL F s k := by
  show entSoftL ([e0] ++ ([e1] ++ F)) s k = _
  rw [entSoftL_appC, entSoftL_appC, entSoftL_oneN k C.hs0, entSoftL_oneN k C.hs1]
  rfl

theorem flightNil (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) {k : Nat}
    (hk : s.g.bo ≤ k) : entOwnL F s k = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 (fun x hx => ?_)
  obtain ⟨e', he', _, a, _⟩ := mem_entOwnL.1 hx
  have := hF e' he'
  omega

theorem softNil (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (F : List (LazyEnt LS)) {k : Nat}
    (hk : ∀ o' c, HoonMap.get s.soft o' = some c → c.head ≠ k) : entSoftL F s k = [] :=
  entSoft_nil (ents := F) hk

/-! ### The raw blocks -/

theorem rawTgt (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {x : Nat} {b0 : Blob}
    (hb0 : HoonMap.get (sC).g.blocks x = some b0) {w : Nat} (hw : w ∈ finTargets b0.fin) :
    (x = o ∧ w = s.g.bo + 4) ∨ (x = s.g.bo + 2 ∧ w ∈ finTargets b.fin) ∨
    (x = s.g.bo + 4 ∧ (w = s.g.bo ∨ w = s.g.bo + 1)) ∨ ((x = s.g.bo ∨ x = s.g.bo + 1) ∧ w = s.g.bo + 3) ∨
    (x = s.g.bo + 3 ∧ w = s.g.bo + 2) ∨
    (x ≠ o ∧ x < s.g.bo ∧ ∃ bx, HoonMap.get s.g.blocks x = some bx ∧ w ∈ finTargets bx.fin) := by
  have hb1 : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x = some b0 := hb0
  rw [cutG_blocks] at hb1
  by_cases h1 : x = o
  · rw [ite_eq_left h1] at hb1; cases hb1
    exact Or.inl ⟨h1, by simpa [finTargets] using hw⟩
  rw [ite_eq_right h1] at hb1
  by_cases h2 : x = s.g.bo + 2
  · rw [ite_eq_left h2] at hb1; cases hb1
    exact Or.inr (Or.inl ⟨h2, hw⟩)
  rw [ite_eq_right h2] at hb1
  by_cases h3 : x = s.g.bo + 4
  · rw [ite_eq_left h3] at hb1; cases hb1
    exact Or.inr (Or.inr (Or.inl ⟨h3, by simpa [finTargets, jmp0] using hw⟩))
  rw [ite_eq_right h3] at hb1
  by_cases h4 : x = s.g.bo + 1
  · rw [ite_eq_left h4] at hb1; cases hb1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h4, by simpa [finTargets] using hw⟩)))
  rw [ite_eq_right h4] at hb1
  by_cases h5 : x = s.g.bo
  · rw [ite_eq_left h5] at hb1; cases hb1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h5, by simpa [finTargets] using hw⟩)))
  rw [ite_eq_right h5] at hb1
  by_cases h6 : x = s.g.bo + 3
  · rw [ite_eq_left h6] at hb1; cases hb1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by simpa [finTargets, jmp0] using hw⟩))))
  rw [ite_eq_right h6] at hb1
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, (C.ok.lab _ _ hb1).1, b0, hb1, hw⟩))))

/-- No block jumps to an old label behind the cut that no block jumped to before. -/
theorem noJmp (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {tgt : Nat}
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → tgt ∉ finTargets b0.fin) (htb : tgt < s.g.bo) :
    ∀ y b0, HoonMap.get (sC).g.blocks y = some b0 → tgt ∉ finTargets b0.fin := by
  intro y b0 hb0 hm
  rcases C.rawTgt hb0 hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, bx, hbx, h⟩
  · omega
  · exact hnj o b C.hb h
  · omega
  · omega
  · omega
  · exact hnj y bx hbx h

/-! ### The views -/

/-- The view at a label that is none of the six is the same. -/
theorem viewOld (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {k : Nat} (hko : k ≠ o)
    (hk : k < s.g.bo ∨ s.g.bo + 5 ≤ k) : viewE ([e0, e1] ++ F) sC k = viewE ([e] ++ F) s k := by
  by_cases hk0 : k = 0
  · rw [hk0, viewE_zero, viewE_zero]
  · rw [viewE_ne _ _ hk0, viewE_ne _ _ hk0]
    have hraw : HoonMap.get (sC).g.blocks k = HoonMap.get s.g.blocks k := by
      show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks k = _
      rw [cutG_blocks, ite_eq_right hko, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have hown : entOwnL ([e0, e1] ++ F) sC k = entOwnL ([e] ++ F) s k := by
      rw [C.ownB, C.ownA, ite_eq_right (by rw [C.he0]; omega), ite_eq_right (by rw [C.he1]; omega),
        ite_eq_right (by rw [C.he]; exact fun h => hko h.symm)]
      rfl
    have hsoft : entSoftL ([e0, e1] ++ F) sC k = entSoftL ([e] ++ F) s k := by
      rw [C.softB, C.softA]
    rw [hraw, hown, hsoft]
    cases hb0 : HoonMap.get s.g.blocks k with
    | none => rfl
    | some bk =>
      have h1 : bk.par.map (unproxy (sC).g.cond) = bk.par.map (unproxy s.g.cond) :=
        List.map_congr_left fun x hx => C.u_old (C.ok.defs k bk hb0 x (List.mem_append_left _ hx))
      have h2 : (bk.body ++ reqOps s.soft k).map (renPole (unproxy (sC).g.cond)) =
          (bk.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) :=
        List.map_congr_left fun p hp => renPole_congr _ _ p fun x hx => C.u_old (by
          rcases List.mem_append.1 hp with h | h
          · exact C.ok.uses k bk hb0 x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, h, hx⟩))
          · exact reqOps_regs_lt C.ok k p h x hx)
      have h3 : renFin (unproxy (sC).g.cond) bk.fin = renFin (unproxy s.g.cond) bk.fin :=
        renFin_congr _ _ _ fun x hx => C.u_old (C.ok.uses k bk hb0 x (List.mem_append_right _ hx))
      show some (⟨bk.par.map (unproxy (sC).g.cond),
          fillOps (entOwnL ([e] ++ F) s k) ++ (bk.body ++ reqOps s.soft k).map (renPole (unproxy (sC).g.cond)) ++
            fillOps (entSoftL ([e] ++ F) s k), renFin (unproxy (sC).g.cond) bk.fin⟩ : Blob) = _
      rw [h1, h2, h3]
      rfl

/-- The view before at the cut block: the fills of the entry and of the entries in flight at it, the body. -/
theorem viewAo (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) :
    viewE ([e] ++ F) s o = some ⟨[], fillOps (flattenNeed t ++ entOwnL F s o) ++
      b.body.map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) b.fin⟩ := by
  have h := viewE_at (ents := [e] ++ F) (own := flattenNeed t ++ entOwnL F s o) C.ho0 C.hb
    (reqOps_nil C.noHead) (by rw [C.ownA, ite_eq_left C.he, C.hen])
    (by rw [C.softA]; exact C.softNil F C.noHead)
  rw [h, C.hpar]
  rfl

/-- The view behind at the cut block: the fills of the entries in flight, a hop to the test. -/
theorem viewBo (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) :
    viewE ([e0, e1] ++ F) sC o = some ⟨[], fillOps (entOwnL F s o), Termin.hop (jmp0 (s.g.bo + 4))⟩ := by
  have ho := C.ho
  have hraw : HoonMap.get (sC).g.blocks o =
      some { b with body := [], fin := Termin.hop ⟨[], s.g.bo + 4⟩ } := by
    show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks o = _
    rw [cutG_blocks, ite_eq_left rfl]
  have h := viewE_at (ents := [e0, e1] ++ F) (s := sC) (own := entOwnL F s o) C.ho0 hraw
    (reqOps_nil C.noHead)
    (by rw [C.ownB, ite_eq_right (by rw [C.he0]; omega), ite_eq_right (by rw [C.he1]; omega)]; rfl)
    (by rw [C.softB]; exact C.softNil F C.noHead)
  rw [h]
  show some (⟨b.par.map _, fillOps (entOwnL F s o) ++ [], Termin.hop ⟨[], s.g.bo + 4⟩⟩ : Blob) = _
  rw [C.hpar, List.append_nil]
  rfl

/-- The view behind at the test: it reads the flag. -/
theorem viewB4 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    viewE ([e0, e1] ++ F) sC (s.g.bo + 4) =
      some ⟨[], [], Termin.brz g (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ := by
  have ho := C.ho
  have hraw : HoonMap.get (sC).g.blocks (s.g.bo + 4) =
      some ⟨[], [], Termin.brz R (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ := by
    show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 4) = _
    rw [cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have h := viewE_at (ents := [e0, e1] ++ F) (s := sC) (own := []) (by omega) hraw
    (reqOps_nil (C.noHeadNew (by omega)))
    (by rw [C.ownB, ite_eq_right (by rw [C.he0]; omega), ite_eq_right (by rw [C.he1]; omega),
          C.flightNil hF (by omega)]; rfl)
    (by rw [C.softB]; exact C.softNil F (C.noHeadNew (by omega)))
  rw [h]
  show some (⟨[], [], Termin.brz (unproxy (sC).g.cond R) (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ : Blob) = _
  rw [C.u_R]

/-- The view behind at the first new block: the fills of the first copy, a hop with them to the join. -/
theorem viewB0 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    viewE ([e0, e1] ++ F) sC s.g.bo =
      some ⟨[], fillOps (flattenNeed t0), Termin.hop ⟨(flattenNeed t0).map some, s.g.bo + 3⟩⟩ := by
  have ho := C.ho
  have hraw : HoonMap.get (sC).g.blocks s.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, s.g.bo + 3⟩⟩ := by
    show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks s.g.bo = _
    rw [cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have h := viewE_at (ents := [e0, e1] ++ F) (s := sC) (own := flattenNeed t0) (by omega) hraw
    (reqOps_nil (C.noHeadNew (Nat.le_refl _)))
    (by rw [C.ownB, ite_eq_left C.he0, ite_eq_right (by rw [C.he1]; omega), C.flightNil hF (Nat.le_refl _), C.hn0,
          List.nil_append, List.append_nil])
    (by rw [C.softB]; exact C.softNil F (C.noHeadNew (Nat.le_refl _)))
  rw [h]
  show some (⟨[], fillOps (flattenNeed t0) ++ [],
    Termin.hop ⟨((flattenNeed t0).map some).map (Option.map (unproxy (sC).g.cond)), s.g.bo + 3⟩⟩ : Blob) = _
  rw [List.append_nil, C.mapfix _ (fun x hx => C.u_fresh (Or.inl hx))]

/-- The view behind at the second new block. -/
theorem viewB1 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    viewE ([e0, e1] ++ F) sC (s.g.bo + 1) =
      some ⟨[], fillOps (flattenNeed t1), Termin.hop ⟨(flattenNeed t1).map some, s.g.bo + 3⟩⟩ := by
  have ho := C.ho
  have hraw : HoonMap.get (sC).g.blocks (s.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, s.g.bo + 3⟩⟩ := by
    show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 1) = _
    rw [cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have h := viewE_at (ents := [e0, e1] ++ F) (s := sC) (own := flattenNeed t1) (by omega) hraw
    (reqOps_nil (C.noHeadNew (Nat.le_succ _)))
    (by rw [C.ownB, ite_eq_right (by rw [C.he0]; omega), ite_eq_left C.he1, C.flightNil hF (Nat.le_succ _), C.hn1,
          List.nil_append, List.append_nil])
    (by rw [C.softB]; exact C.softNil F (C.noHeadNew (Nat.le_succ _)))
  rw [h]
  show some (⟨[], fillOps (flattenNeed t1) ++ [],
    Termin.hop ⟨((flattenNeed t1).map some).map (Option.map (unproxy (sC).g.cond)), s.g.bo + 3⟩⟩ : Blob) = _
  rw [List.append_nil, C.mapfix _ (fun x hx => C.u_fresh (Or.inr hx))]

/-- The view behind at the join: its parameters are the registers of the need that is met. -/
theorem viewB3 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    viewE ([e0, e1] ++ F) sC (s.g.bo + 3) =
      some ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩ := by
  have ho := C.ho
  have hraw : HoonMap.get (sC).g.blocks (s.g.bo + 3) =
      some ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩ := by
    show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 3) = _
    rw [cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  have h := viewE_at (ents := [e0, e1] ++ F) (s := sC) (own := []) (by omega) hraw
    (reqOps_nil (C.noHeadNew (by omega)))
    (by rw [C.ownB, ite_eq_right (by rw [C.he0]; omega), ite_eq_right (by rw [C.he1]; omega),
          C.flightNil hF (by omega)]; rfl)
    (by rw [C.softB]; exact C.softNil F (C.noHeadNew (by omega)))
  rw [h]
  have hm : (flattenNeed t).map (unproxy (sC).g.cond) = flattenNeed t :=
    (List.map_congr_left (g := id) fun x hx => C.u_t hx).trans (List.map_id _)
  show some (⟨(flattenNeed t).map (unproxy (sC).g.cond), [], Termin.hop (jmp0 (s.g.bo + 2))⟩ : Blob) = _
  rw [hm]

/-- The view behind at the block of the body: what the cut block held. -/
theorem viewB2 (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    viewE ([e0, e1] ++ F) sC (s.g.bo + 2) =
      some ⟨[], b.body.map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) b.fin⟩ := by
  have ho := C.ho
  have hraw : HoonMap.get (sC).g.blocks (s.g.bo + 2) = some ⟨[], b.body, b.fin⟩ := by
    show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 2) = _
    rw [cutG_blocks, ite_eq_right (by omega), ite_eq_left rfl]
  have h := viewE_at (ents := [e0, e1] ++ F) (s := sC) (own := []) (by omega) hraw
    (reqOps_nil (C.noHeadNew (by omega)))
    (by rw [C.ownB, ite_eq_right (by rw [C.he0]; omega), ite_eq_right (by rw [C.he1]; omega),
          C.flightNil hF (by omega)]; rfl)
    (by rw [C.softB]; exact C.softNil F (C.noHeadNew (by omega)))
  rw [h]
  have h2 : b.body.map (renPole (unproxy (sC).g.cond)) = b.body.map (renPole (unproxy s.g.cond)) :=
    List.map_congr_left fun p hp => renPole_congr _ _ p fun x hx =>
      C.u_old (C.ok.uses o b C.hb x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hx⟩)))
  have h3 : renFin (unproxy (sC).g.cond) b.fin = renFin (unproxy s.g.cond) b.fin :=
    renFin_congr _ _ _ fun x hx => C.u_old (C.ok.uses o b C.hb x (List.mem_append_right _ hx))
  show some (⟨[], b.body.map (renPole (unproxy (sC).g.cond)), renFin (unproxy (sC).g.cond) b.fin⟩ : Blob) = _
  rw [h2, h3]

/-! ### The homes -/

/-- Every edge behind goes, between the homes, along a way before. -/
theorem hedge (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    ∀ x b' j, viewE ([e0, e1] ++ F) sC x = some b' → j ∈ getJmps b'.fin →
      GFrom (viewE ([e] ++ F) s) (cutHome s.g.bo o x) (cutHome s.g.bo o j.there) := by
  intro x b' j hb' hj
  have ho := C.ho
  obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ _ hb'
  rcases C.rawTgt hb0 (hjj j hj) with ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hlt, bx, hbx, hw⟩
  · have e1' : cutHome s.g.bo o x = o := by rw [hx]; exact cutHome_lt ho
    have e2' : cutHome s.g.bo o j.there = o := cutHome_ge (by omega)
    rw [e1', e2']
    exact GFrom.refl _
  · have hjt : j.there < s.g.bo := (C.ok.lab _ _ C.hb).2 _ hw
    rw [hx, C.viewB2 hF] at hb'
    cases hb'
    rw [hx, cutHome_ge (by omega), cutHome_lt hjt]
    exact GFrom.step C.viewAo hj (GFrom.refl _)
  · rw [cutHome_ge (by omega), cutHome_ge (by omega)]
    exact GFrom.refl _
  · rw [cutHome_ge (by omega), cutHome_ge (by omega)]
    exact GFrom.refl _
  · rw [cutHome_ge (by omega), cutHome_ge (by omega)]
    exact GFrom.refl _
  · have hjt : j.there < s.g.bo := (C.ok.lab _ _ hbx).2 _ hw
    rw [C.viewOld hx (Or.inl hlt)] at hb'
    rw [cutHome_lt hlt, cutHome_lt hjt]
    exact GFrom.step hb' hj (GFrom.refl _)

/-- What a block behind defines is defined at or below its home before, or is a new register. -/
theorem hdefs (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F) :
    ∀ z bz r, viewE ([e0, e1] ++ F) sC z = some bz → r ∈ blockDefs bz →
      DefB (viewE ([e] ++ F) s) (cutHome s.g.bo o z) r ∨ s.g.re ≤ r := by
  intro z bz r hz hr
  have ho := C.ho
  rcases (by omega : (z < s.g.bo ∧ z ≠ o) ∨ z = o ∨ z = s.g.bo ∨ z = s.g.bo + 1 ∨ z = s.g.bo + 2 ∨
      z = s.g.bo + 3 ∨ z = s.g.bo + 4 ∨ s.g.bo + 5 ≤ z) with ⟨h1, h2⟩ | h | h | h | h | h | h | h
  · rw [C.viewOld h2 (Or.inl h1)] at hz
    rw [cutHome_lt h1]
    exact Or.inl ⟨z, bz, GFrom.refl _, hz, hr⟩
  · rw [h, C.viewBo] at hz
    cases hz
    rw [h, cutHome_lt ho]
    exact Or.inl ⟨o, _, GFrom.refl _, C.viewAo,
      mem_defs_fill (Or.inl (List.mem_append_right _ (defs_fill0 hr)))⟩
  · rw [h, C.viewB0 hF] at hz
    cases hz
    exact Or.inr (C.hfresh r (Or.inl (defs_fill0 hr))).1
  · rw [h, C.viewB1 hF] at hz
    cases hz
    exact Or.inr (C.hfresh r (Or.inr (defs_fill0 hr))).1
  · rw [h, C.viewB2 hF] at hz
    cases hz
    have hr1 : r ∈ (b.body.map (renPole (unproxy s.g.cond))).filterMap aliasDst := hr
    rw [h, cutHome_ge (by omega)]
    exact Or.inl ⟨o, _, GFrom.refl _, C.viewAo, mem_defs_fill (Or.inr hr1)⟩
  · rw [h, C.viewB3 hF] at hz
    cases hz
    have hr1 : r ∈ flattenNeed t ++ [] := hr
    rw [List.append_nil] at hr1
    rw [h, cutHome_ge (by omega)]
    exact Or.inl ⟨o, _, GFrom.refl _, C.viewAo, mem_defs_fill (Or.inl (List.mem_append_left _ hr1))⟩
  · rw [h, C.viewB4 hF] at hz
    cases hz
    have hr1 : r ∈ ([] : List Nat) := hr
    cases hr1
  · rw [C.viewOld (by omega) (Or.inr h)] at hz
    have := viewE_lt C.ok hz
    omega

/-- A way behind from an old block that is below the cut block in the order of the jumps stays among the old
blocks other than the cut block. -/
theorem below (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {rank : Nat → Nat}
    (hrk : ∀ o' b', HoonMap.get s.g.blocks o' = some b' → ∀ w ∈ finTargets b'.fin, rank w < rank o')
    {x z : Nat} (hg : GFrom (viewE ([e0, e1] ++ F) sC) x z) :
    x < s.g.bo → rank x < rank o → z < s.g.bo ∧ z ≠ o := by
  have hne : ∀ {y : Nat}, rank y < rank o → y ≠ o := fun h e' => by
    rw [e'] at h; exact Nat.lt_irrefl _ h
  induction hg with
  | refl x => exact fun hx hr => ⟨hx, hne hr⟩
  | step hb hj _ ih =>
    intro hx hr
    rw [C.viewOld (hne hr) (Or.inl hx)] at hb
    obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ _ hb
    have hw := hjj _ hj
    exact ih ((C.ok.lab _ _ hb0).2 _ hw) (Nat.lt_trans (hrk _ _ hb0 _ hw) hr)

/-- **No new register is defined at or below the join.** -/
theorem freshND (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F)
    (hFr : ∀ e' ∈ F, ∀ r ∈ flattenNeed e'.sure.ned, r < s.g.re) {r : Nat} (hr : s.g.re ≤ r) :
    ¬ DefB (viewE ([e0, e1] ++ F) sC) (s.g.bo + 3) r := by
  rintro ⟨z, bz, hg, hz, hrz⟩
  obtain ⟨rank, hrk, _⟩ := C.ok.acyc
  have hE : ∀ e' ∈ [e] ++ F, ∀ r ∈ flattenNeed e'.sure.ned, r < s.g.re := by
    intro e' he' r' hr'
    rcases List.mem_append.1 he' with h | h
    · rw [List.mem_singleton.1 h, C.hen] at hr'
      exact (C.ht r' hr').1
    · exact hFr e' h r' hr'
  rcases gFrom_inv hg with e3 | ⟨b3, j3, hb3, hj3, rest⟩
  · rw [e3, C.viewB3 hF] at hz
    cases hz
    have h1 : r ∈ flattenNeed t ++ [] := hrz
    rw [List.append_nil] at h1
    have := (C.ht r h1).1
    omega
  · rw [C.viewB3 hF] at hb3
    cases hb3
    have e3 : j3 = jmp0 (s.g.bo + 2) := by simpa [getJmps] using hj3
    rw [e3] at rest
    have rest' : GFrom (viewE ([e0, e1] ++ F) sC) (s.g.bo + 2) z := rest
    rcases gFrom_inv rest' with e2 | ⟨b2, j2, hb2, hj2, rest2⟩
    · rw [e2, C.viewB2 hF] at hz
      cases hz
      have h1 : r ∈ (b.body.map (renPole (unproxy s.g.cond))).filterMap aliasDst := hrz
      have := viewE_defs_lt C.ok hE (C.viewAo (F := F)) (mem_defs_fill (Or.inr h1))
      omega
    · rw [C.viewB2 hF] at hb2
      cases hb2
      have hw := renFin_tgt hj2
      obtain ⟨hzn, hzo⟩ := C.below hrk rest2 ((C.ok.lab _ _ C.hb).2 _ hw) (hrk _ _ C.hb _ hw)
      rw [C.viewOld hzo (Or.inl hzn)] at hz
      have := viewE_defs_lt C.ok hE hz hrz
      omega

/-- The old jumps: the same jumps to the same blocks, passing old registers. -/
theorem hold (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) :
    ∀ y b' j r, (y < s.g.bo ∧ y ≠ o) → viewE ([e0, e1] ++ F) sC y = some b' → j ∈ getJmps b'.fin →
      some r ∈ j.args → (∃ b1, viewE ([e] ++ F) s y = some b1 ∧ j ∈ getJmps b1.fin) ∧
        cutHome s.g.bo o j.there = j.there ∧ ¬ (s.g.re ≤ r) := by
  intro y b' j r hy hb' hj hr
  rw [C.viewOld hy.2 (Or.inl hy.1)] at hb'
  obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ _ hb'
  have := viewE_arg_lt C.ok hb' hj hr
  exact ⟨⟨b', hb', hj⟩, cutHome_lt ((C.ok.lab _ _ hb0).2 _ (hjj j hj)), by omega⟩

/-- The jumps of the six blocks. -/
theorem hnewA (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) (hF : FlightOK s F)
    (hFr : ∀ e' ∈ F, ∀ r ∈ flattenNeed e'.sure.ned, r < s.g.re) (h0 : ArgND (viewE ([e] ++ F) s)) :
    ∀ y b' j r, ¬ (y < s.g.bo ∧ y ≠ o) → viewE ([e0, e1] ++ F) sC y = some b' → j ∈ getJmps b'.fin →
      some r ∈ j.args → ¬ DefB (viewE ([e0, e1] ++ F) sC) j.there r := by
  intro y b' j r hy hb' hj hr hd
  have ho := C.ho
  rcases (by omega : y = o ∨ y = s.g.bo ∨ y = s.g.bo + 1 ∨ y = s.g.bo + 2 ∨ y = s.g.bo + 3 ∨
      y = s.g.bo + 4 ∨ s.g.bo + 5 ≤ y) with h | h | h | h | h | h | h
  · rw [h, C.viewBo] at hb'
    cases hb'
    have e' : j = jmp0 (s.g.bo + 4) := by simpa [getJmps] using hj
    rw [e'] at hr
    exact absurd hr (by simp [jmp0])
  · rw [h, C.viewB0 hF] at hb'
    cases hb'
    have e' : j = ⟨(flattenNeed t0).map some, s.g.bo + 3⟩ := by simpa [getJmps] using hj
    rw [e'] at hr hd
    have hr' : r ∈ flattenNeed t0 := by simpa using hr
    exact C.freshND hF hFr (C.hfresh r (Or.inl hr')).1 hd
  · rw [h, C.viewB1 hF] at hb'
    cases hb'
    have e' : j = ⟨(flattenNeed t1).map some, s.g.bo + 3⟩ := by simpa [getJmps] using hj
    rw [e'] at hr hd
    have hr' : r ∈ flattenNeed t1 := by simpa using hr
    exact C.freshND hF hFr (C.hfresh r (Or.inr hr')).1 hd
  · rw [h, C.viewB2 hF] at hb'
    cases hb'
    have hA := h0 o _ j C.viewAo hj r hr
    have hjt : j.there < s.g.bo := (C.ok.lab _ _ C.hb).2 _ (renFin_tgt hj)
    rcases DefB.home (cutHome s.g.bo o) (fun r => s.g.re ≤ r) (C.hedge hF) (C.hdefs hF) hd with h1 | h1
    · rw [cutHome_lt hjt] at h1
      exact hA h1
    · have h1' : s.g.re ≤ r := h1
      have := viewE_arg_lt C.ok (C.viewAo (F := F)) hj hr
      omega
  · rw [h, C.viewB3 hF] at hb'
    cases hb'
    have e' : j = jmp0 (s.g.bo + 2) := by simpa [getJmps] using hj
    rw [e'] at hr
    exact absurd hr (by simp [jmp0])
  · rw [h, C.viewB4 hF] at hb'
    cases hb'
    have e' : j = jmp0 s.g.bo ∨ j = jmp0 (s.g.bo + 1) := by simpa [getJmps] using hj
    rcases e' with e' | e' <;> (rw [e'] at hr; exact absurd hr (by simp [jmp0]))
  · rw [C.viewOld (by omega) (Or.inr h)] at hb'
    have := viewE_lt C.ok hb'
    omega

/-! ### The three clauses -/

set_option maxHeartbeats 800000 in
/-- **The view law of the cut**, from the bundle. -/
theorem vw (C : CutV s o b tag g t t0 t1 R j0 e e0 e1) {tgt : Nat} {gS : List Nat} (hgS : g ∈ gS)
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → tgt ∉ finTargets b0.fin) (htb : tgt < s.g.bo) :
    VwG s sC [e] tgt gS [e0, e1] tgt gS := by
  have ho := C.ho
  obtain ⟨rank, hrk, _⟩ := C.ok.acyc
  refine ⟨?_, ?_, ?_⟩
  · intro F hF _ h' hh' r hl
    have hl' : Live (viewE ([e0, e1] ++ F) sC) tgt r := by
      rw [← List.mem_singleton.1 hh']; exact hl
    have key := Live.cut (G := viewE ([e] ++ F) s) (G' := viewE ([e0, e1] ++ F) sC) (fun r => r = g)
      (o := o) (oif := s.g.bo + 4) (o0 := s.g.bo) (o1 := s.g.bo + 1) (barg := s.g.bo + 3) (oin := s.g.bo + 2)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            and_true, not_false_eq_true]
          omega)
      C.viewAo C.viewBo (C.viewB4 hF) (C.viewB0 hF) (C.viewB1 hF) (C.viewB3 hF) (C.viewB2 hF)
      (fun k hk => by
        have hk' : ¬ (k = o ∨ k = s.g.bo + 4 ∨ k = s.g.bo ∨ k = s.g.bo + 1 ∨ k = s.g.bo + 3 ∨
          k = s.g.bo + 2) := hk
        exact C.viewOld (by omega) (by omega))
      (fun x b' j hx hb' hj hc => by
        obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ _ hb'
        have := (C.ok.lab _ _ hb0).2 _ (hjj j hj)
        have hc' : j.there = o ∨ j.there = s.g.bo + 4 ∨ j.there = s.g.bo ∨ j.there = s.g.bo + 1 ∨
          j.there = s.g.bo + 3 ∨ j.there = s.g.bo + 2 := hc
        omega)
      (fun j hj hc => by
        have hw := renFin_tgt hj
        have h1 := (C.ok.lab _ _ C.hb).2 _ hw
        have h2 := hrk _ _ C.hb _ hw
        have hc' : j.there = o ∨ j.there = s.g.bo + 4 ∨ j.there = s.g.bo ∨ j.there = s.g.bo + 1 ∨
          j.there = s.g.bo + 3 ∨ j.there = s.g.bo + 2 := hc
        rcases hc' with h | h | h | h | h | h
        · rw [h] at h2; exact Nat.lt_irrefl _ h2
        all_goals omega)
      rfl
      (fun i r h => by
        obtain ⟨_, hr⟩ := readAt_fill h
        exact absurd hr (by simp [finRegs, Opt.jmpRegs, jmp0]))
      (fun r hr hT => by
        rw [fillOps_dst] at hr ⊢
        rcases List.mem_append.1 hr with h | h
        · exact absurd h hT
        · exact h)
      (fun i r h => by
        obtain ⟨hi, hr⟩ := readAt_fill h
        refine Or.inr ?_
        rw [hi, List.take_length, fillOps_dst]
        exact mem_hopRegs hr)
      (fun i r h => by
        obtain ⟨hi, hr⟩ := readAt_fill h
        refine Or.inr ?_
        rw [hi, List.take_length, fillOps_dst]
        exact mem_hopRegs hr)
      hl'
      (by
        by_cases h : tgt = o
        · exact Or.inl h
        · refine Or.inr fun hc => ?_
          have hc' : tgt = o ∨ tgt = s.g.bo + 4 ∨ tgt = s.g.bo ∨ tgt = s.g.bo + 1 ∨ tgt = s.g.bo + 3 ∨
            tgt = s.g.bo + 2 := hc
          omega)
    rcases key with h | h
    · by_cases hr : r ∈ gS
      · exact Or.inl hr
      · exact Or.inr ⟨hr, tgt, List.mem_singleton.2 rfl, h⟩
    · have h' : r = g := h
      exact Or.inl (by rw [h']; exact hgS)
  · intro F X hF _ hFr _ h0 _
    refine ⟨?_, ArgNS.of_noJmp (C.noJmp hnj htb) _⟩
    exact ArgND.home h0 (cutHome s.g.bo o) (fun r => s.g.re ≤ r) (fun y => y < s.g.bo ∧ y ≠ o) (C.hedge hF)
      (C.hdefs hF) C.hold (C.hnewA hF hFr h0)
  · intro F X hF _ _ _ hS
    obtain ⟨⟨hND, hAP⟩, hNS, _⟩ := hS
    have ureq : ∀ o' c, HoonMap.get s.soft o' = some c → ∀ q ∈ c.req,
        unproxy (sC).g.cond q.1 = unproxy s.g.cond q.1 :=
      fun o' c hc q hq => C.u_old (C.ok.soft.req o' c hc q hq).1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro o' c hc q hq hd
      have hc' : HoonMap.get s.soft o' = some c := hc
      rw [ureq o' c hc' q hq] at hd
      rcases DefB.home (cutHome s.g.bo o) (fun r => s.g.re ≤ r) (C.hedge hF) (C.hdefs hF) hd with h1 | h1
      · rw [cutHome_lt (C.ok.key_lt hc')] at h1
        exact hND o' c hc' q hq h1
      · have h1' : s.g.re ≤ unproxy s.g.cond q.1 := h1
        have := unproxy_lt C.ok (C.ok.soft.req o' c hc' q hq).1
        omega
    · refine ⟨fun o' c hc q hq e' he' hh => ?_, fun c e' hc q hq z hz => ?_⟩
      · have hc' : HoonMap.get s.soft o' = some c := hc
        have hh' : softHome s e'.o = some c.head := hh
        rw [ureq o' c hc' q hq]
        rcases List.mem_append.1 he' with h | h
        · exfalso
          have hn : softHome s e'.o = none := by
            rcases List.mem_cons.1 h with h | h
            · rw [h]; exact C.hs0
            · rw [List.mem_singleton.1 h]; exact C.hs1
          rw [hn] at hh'
          cases hh'
        · exact hAP.1 o' c hc' q hq e' (List.mem_append_right _ h) hh'
      · have hc' : HoonMap.get s.soft c = some e' := hc
        have := (C.ok.soft.req c e' hc' q hq).2 z hz
        have hR := C.hR
        show HoonMap.get (HoonMap.put s.g.cond R (g, tag)) z = none
        rw [HoonMap.get_put, ite_eq_right (by omega)]
        exact hAP.2 c e' hc' q hq z hz
    · intro o' c hc q hq hg
      have hc' : HoonMap.get s.soft o' = some c := hc
      rw [ureq o' c hc' q hq]
      have h1 := gFrom_home (cutHome s.g.bo o) (C.hedge hF) hg
      rw [cutHome_lt (C.ok.key_lt hc'), cutHome_lt htb] at h1
      exact hNS o' c hc' q hq h1
    · intro e' he' p hp
      have hp' : HoonMap.get s.sofp e'.o = some p := hp
      exfalso
      rcases List.mem_cons.1 he' with h | h
      · rw [h, C.he0, sofp_none_of_ge C.ok (Nat.le_refl _)] at hp'
        cases hp'
      · rw [List.mem_singleton.1 h, C.he1, sofp_none_of_ge C.ok (Nat.le_succ _)] at hp'
        cases hp'

end CutV

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **The cut of `+meet-lax` as a view law** (`cutG` alone): from the side with the entry `e` at the cut block (the
need `t`) to the side with the entries `e0`, `e1` at the two new blocks (the copies `t0`, `t1`), the target and the
sure registers the same; the flag `g` is among the sure registers.  For the binder `htb` see the top of the file. -/
theorem cut_vw {s : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat} {j0 : Jmp}
    (hok : StOK s) (ho : o < s.g.bo) (htag : HoonMap.get s.g.tags o = some tag)
    (hb : HoonMap.get s.g.blocks o = some b) (hpar : b.par = []) (hfin : b.fin = Termin.hop j0)
    (hg : g < s.g.re) (hgc : HoonMap.get s.g.cond g = none) (hR : s.g.re ≤ R)
    (ht : ∀ x ∈ flattenNeed t, x < s.g.re ∧ HoonMap.get s.g.cond x = none) (hnd : (flattenNeed t).Nodup)
    (sh0 : Shape t0 t) (sh1 : Shape t1 t) (nd0 : (flattenNeed t0).Nodup) (nd1 : (flattenNeed t1).Nodup)
    (hap : ∀ x ∈ flattenNeed t0, x ∉ flattenNeed t1)
    (hfresh : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → s.g.re ≤ x ∧ x < R)
    (hbare : Bare s o) (hsp : HoonMap.get s.sofp o = none)
    {tgt : Nat} {gS : List Nat} (hgS : g ∈ gS) (hgl : ∀ r ∈ gS, r < s.g.re)
    (htg : ∀ r ∈ flattenNeed t, r ∉ gS)
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → tgt ∉ finTargets b0.fin)
    (hso : HoonMap.get s.soft tgt = none) (htb : tgt < s.g.bo)
    {e e0 e1 : LazyEnt LS} (he : e.o = o) (hen : e.sure.ned = t)
    (he0 : e0.o = s.g.bo) (hn0 : e0.sure.ned = t0) (he1 : e1.o = s.g.bo + 1) (hn1 : e1.sure.ned = t1) :
    Total.VwG s ⟨cutG s.g o b tag g t t0 t1 R, s.soft, s.sofp⟩ [e] tgt gS [e0, e1] tgt gS :=
  (Total.CutV.mk (j0 := j0) hok ho (hok.blk_ne_zero hb) htag hb hpar hfin hR ht hfresh hsp he hen he0 hn0 he1
    hn1).vw hgS hnj htb

end Formalization.SkaModel.RunSpec
