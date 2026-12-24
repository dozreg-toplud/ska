import lemmas.Total.OptSwitchT
import lemmas.Total.OptPasses
import lemmas.Link.Mold.OptOnceEq
import lemmas.Link.Mold.Op
import lemmas.Link.Lib.Lists
import lemmas.Link.Lib.By
import lemmas.Link.Lib.In
import lemmas.Link.Lib.LSet
import lemmas.Ska.OptAliasLti

/-!
# `+switch-chains` in the shape the Nock computes: the twin and its equation (track L2M, run seven)

The driver's pass is `TotOpt.Opt.switchChains sfuel` (`lemmas/Total/OptSwitchT.lean`).  The Nock of the pill
(Hoon 9562..9792, 18 bells) differs from that model in its DATA, not in what it decides:

* `uses=(map @uvre @ud)` is one map, built by a `+rep:by` over the blocks with three rolls of `put`
  (`usePutC`, `usesOpC`, `usesBlockC`, `usesFoldC`, `usesC`); the model counts per register (`usesOf`).
  `+get-regs` answers `~` at `%lti` (`getRegsH`): `usesC_eq` is under `Opt.NoLti`.
* `test-of`, `chain-of`, `plain-of`, `plains-of` read the count through a function (`testOfU` .. `plainsOfU`: the
  model's text with `u` for `usesOf bl`; equal to the model at `u := usesOf bl` by `rfl`).
* `saw=(set @)` of `cases` and `done=(set @uwoo)` of the walk are sets (`casesLoopC`, `switchTagC`,
  `switchPlainC`, `switchWalkC` on a class `HoonSet`); `+sort` is total (`qsortT`; the model's `hsort` has fuel).
* `ned = (sub (mul 2 (lent cas)) 2)` crashes at an empty `cas` (`switchPlainC` has the test; never taken: `cas` of
  a chain is not empty, `casesC_ne_nil`); the trap of `=^  ids  nex` has no value when its fuel runs out
  (`freshIdsC`; the model's `freshIds` returns its state there).
* `nex` is rolled over `~(tap in ~(key by blocks))` (`nexRollC` of the tap of `keySetC`); the model folds
  `MapKeys.keys`: the fold is a maximum, order-free.
* `+bb-topo` and `+rev-cfg` as their links state them: `bbTopoC`, `revCfgC` at `(sy topo)` (`syL`).

`tree` is the model's `stree` as it stands.

**`switchChainsC_eq : Opt.NoLti bl → switchChainsC sfuel bl = (Total.passesH sfuel).switch bl`**, no other
hypothesis: the text the glue `optimizeG_eqHC` (track OPB) takes for `swi`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon
open SkaModel.TotOpt.Opt (STest SPlain SCase usesOf blobMentions smallAtom hedOf2 immOf2 immInto testOf chainOf
  plainOf plainsOf hsort casesAcc casesOf stree nexOf freshIds switchTag switchPlain switchWalk switchChains)

/-! ## `uses` -/

/-- `uses`: a map from a register to how many times it is mentioned. -/
abbrev UsesM := TreapMap mugF Nat

/-- `(~(gut by uses) r 0)`. -/
def useCnt (u : UsesM) (r : Nat) : Nat := (HoonMap.get u r).getD 0

/-- `put`: `|=([r=@uvre acc=(map @uvre @ud)] (~(put by acc) r +((~(gut by acc) r 0))))`. -/
def usePutC (acc : UsesM) (r : Nat) : UsesM := HoonMap.put acc r (useCnt acc r + 1)

/-- The gate of the roll over `body.b`: `|=([op=pole acc=_acc] (roll (get-regs op) put(acc acc)))`. -/
def usesOpC (acc : UsesM) (op : Pole) : UsesM := (getRegsH (Sum.inl op)).foldl usePutC acc

/-- The gate of the `+rep:by`: the rolls over `par.b`, `(get-regs fin.b)`, `body.b`. -/
def usesBlockC (b : Blob) (acc : UsesM) : UsesM :=
  b.body.foldl usesOpC ((getRegsH (Sum.inr b.fin)).foldl usePutC (b.par.foldl usePutC acc))

/-- The `+rep:by` over the blocks, on a list of keys. -/
def usesFoldC (bl : BlM) (keys : List Nat) (acc : UsesM) : UsesM :=
  keys.foldl (fun acc o =>
    match HoonMap.get bl o with
    | some b => usesBlockC b acc
    | none => acc) acc

/-- **`uses`** as the Nock builds it. -/
def usesC (bl : BlM) : UsesM := usesFoldC bl (Opt.MapKeys.keys bl) HoonMap.empty

theorem useCnt_put (acc : UsesM) (x r : Nat) :
    useCnt (usePutC acc x) r = useCnt acc r + (if x = r then 1 else 0) := by
  unfold usePutC useCnt
  rw [HoonMap.get_put]
  by_cases h : x = r
  · subst h; simp
  · have h' : ¬ r = x := fun e => h e.symm
    simp [h, h']

theorem useCnt_foldl (r : Nat) : ∀ (l : List Nat) (acc : UsesM),
    useCnt (l.foldl usePutC acc) r = useCnt acc r + l.count r
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, useCnt_foldl r l, useCnt_put, List.count_cons]
    by_cases h : x = r
    · subst h; simp; omega
    · simp [h]

theorem useCnt_ops (r : Nat) : ∀ (ops : List Pole) (acc : UsesM),
    useCnt (ops.foldl usesOpC acc) r = useCnt acc r + (ops.flatMap Opt.poleRegs).count r
  | [], acc => by simp
  | op :: ops, acc => by
    rw [List.foldl_cons, useCnt_ops r ops, List.flatMap_cons, List.count_append]
    show useCnt ((Opt.poleRegs op).foldl usePutC acc) r + _ = _
    rw [useCnt_foldl]; omega

theorem useCnt_block (b : Blob) (acc : UsesM) (r : Nat) (hb : ∀ n s z o, b.fin ≠ Termin.lti n s z o) :
    useCnt (usesBlockC b acc) r = useCnt acc r + (blobMentions b).count r := by
  unfold usesBlockC blobMentions
  rw [useCnt_ops, useCnt_foldl, useCnt_foldl]
  show _ + List.count r (finRegsH b.fin) + _ = _
  rw [finRegsH_eq b.fin hb, List.count_append, List.count_append]
  omega

theorem useCnt_fold (bl : BlM) (h : Opt.NoLti bl) (r : Nat) : ∀ (keys : List Nat) (acc : UsesM),
    useCnt (usesFoldC bl keys acc) r =
      useCnt acc r + (keys.flatMap fun o => ((HoonMap.get bl o).map blobMentions).getD []).count r
  | [], acc => by simp [usesFoldC]
  | o :: keys, acc => by
    have ih := useCnt_fold bl h r keys
    unfold usesFoldC at ih ⊢
    rw [List.foldl_cons, List.flatMap_cons, List.count_append, ih]
    cases hb : HoonMap.get bl o with
    | none => simp
    | some b =>
      simp only [Option.map_some, Option.getD_some]
      rw [useCnt_block b acc r (h o b hb)]; omega

/-- **The map of the Nock holds the model's counts**, on blocks with no `%lti`. -/
theorem usesC_eq (bl : BlM) (h : Opt.NoLti bl) : useCnt (usesC bl) = usesOf bl := by
  funext r
  unfold usesC usesOf
  rw [useCnt_fold bl h r]
  simp [useCnt, HoonMap.get_empty]

/-! ## `test-of`, `chain-of`, `plain-of`, `plains-of` over a function of the counts -/

/-- `test-of p` with the counts read through `u`: the outer `none` a crash, the inner one no test. -/
def testOfU (u : Nat → Nat) (bl : BlM) (rev : RevM) (p : Nat) : Option (Option STest) :=
  (HoonMap.get bl p).bind fun b =>
  match b.fin with
  | Termin.clq s ⟨[], y⟩ ⟨[], n⟩ =>
    if Opt.getJa rev y ≠ [p] then some none else
    (HoonMap.get bl y).bind fun yb =>
    if yb.par ≠ [] then some none else
    match yb.fin with
    | Termin.eqq l r ⟨[], hit⟩ ⟨[], n'⟩ =>
      if n ≠ n' then some none else
      match yb.body with
      | [i0, i1] =>
        match hedOf2 i0 i1, immOf2 i0 i1 with
        | some (hs, hd), some (mn, md) =>
          if hs ≠ s then some none else
          match smallAtom mn with
          | some c =>
            if ¬ ((l, r) = (hd, md) ∨ (l, r) = (md, hd)) then some none else
            if ¬ (u hd = 2 ∧ u md = 2) then some none else
            some (some ⟨s, c, hit, n, y, hd, md⟩)
          | none => some none
        | _, _ => some none
      | _ => some none
    | _ => some none
  | _ => some none

theorem testOf_U (bl : BlM) (rev : RevM) (p : Nat) : testOf bl rev p = testOfU (usesOf bl) bl rev p := rfl

/-- `chain-of p`, with fuel. -/
def chainOfU (u : Nat → Nat) (bl : BlM) (rev : RevM) : Nat → Nat → Option (List STest)
  | 0, _ => none
  | n + 1, p =>
    (testOfU u bl rev p).bind fun t =>
    match t with
    | none => some []
    | some t =>
      ((HoonMap.get bl t.miss).bind fun nb =>
        if ¬ (nb.par = [] ∧ nb.body = []) then some [] else
        let rm := Opt.getJa rev t.miss
        if ¬ (rm = [p, t.y] ∨ rm = [t.y, p]) then some [] else
        (testOfU u bl rev t.miss).bind fun t2 =>
        match t2 with
        | none => some []
        | some t2 => if t2.s ≠ t.s then some [] else chainOfU u bl rev n t.miss).map (t :: ·)

theorem chainOf_U (bl : BlM) (rev : RevM) : ∀ (n p : Nat), chainOf bl rev n p = chainOfU (usesOf bl) bl rev n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold chainOf chainOfU
    simp only [testOf_U, chainOf_U bl rev n]
    rfl

/-- `plain-of p`. -/
def plainOfU (u : Nat → Nat) (bl : BlM) (p : Nat) : Option (Option SPlain) :=
  (HoonMap.get bl p).bind fun b =>
  match b.fin with
  | Termin.eqq l r ⟨[], hit⟩ ⟨[], miss⟩ =>
    match immInto l r b.body with
    | none => some none
    | some (mn, md) =>
      match smallAtom mn with
      | none => some none
      | some c =>
        if l = r then some none else
        if u md ≠ 2 then some none else
        some (some ⟨if md = l then r else l, c, hit, miss, md⟩)
  | _ => some none

theorem plainOf_U (bl : BlM) (p : Nat) : plainOf bl p = plainOfU (usesOf bl) bl p := rfl

/-- `plains-of p`, with fuel. -/
def plainsOfU (u : Nat → Nat) (bl : BlM) (rev : RevM) : Nat → Nat → Option (List (Nat × SPlain))
  | 0, _ => none
  | n + 1, p =>
    (plainOfU u bl p).bind fun t =>
    match t with
    | none => some []
    | some t =>
      ((HoonMap.get bl t.miss).bind fun nb =>
        if nb.par ≠ [] then some [] else
        match nb.body with
        | [Pole.imm _ _] =>
          if Opt.getJa rev t.miss ≠ [p] then some [] else
          (plainOfU u bl t.miss).bind fun t2 =>
          match t2 with
          | none => some []
          | some t2 => if t2.d ≠ t.d then some [] else plainsOfU u bl rev n t.miss
        | _ => some []).map ((p, t) :: ·)

theorem plainsOf_U (bl : BlM) (rev : RevM) : ∀ (n p : Nat),
    plainsOf bl rev n p = plainsOfU (usesOf bl) bl rev n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold plainsOf plainsOfU
    simp only [plainOf_U, plainsOf_U bl rev n]
    rfl

/-! ## `cases`: `saw` a set, `+sort` total -/

section sets

variable {S : Type} [HoonSet S]

/-- The comparison handed to `+sort` in `cases` (bell `^6/^0/^0`): `|=([a=[c=@ *] b=[c=@ *]] (lth c.a c.b))`. -/
def caseLtC (a b : SCase) : Bool := decide (a.c < b.c)

/-- The trap of `cases`: `saw` a set; at the end the `+sort` by the constants. -/
def casesLoopC : List SCase → S → List SCase → List SCase
  | [], _, acc => qsortT (fun a b => decide (a.c < b.c)) acc
  | x :: t, saw, acc =>
    if x.c ∈ HoonSet.toList saw then casesLoopC t saw acc else casesLoopC t (HoonSet.put saw x.c) (x :: acc)

/-- **`cases`** as the Nock computes it. -/
def casesC (S : Type) [HoonSet S] (ces : List SCase) : List SCase := casesLoopC ces (HoonSet.empty : S) []

/-- The model's fuelled `+sort` returns the total one at any fuel that covers the list. -/
theorem hsort_qsortT {α : Type} (lt : α → α → Bool) : ∀ (n : Nat) (L : List α), L.length ≤ n →
    hsort lt n L = some (qsortT lt L)
  | n, [], _ => by simp [hsort, qsortT]
  | 0, a :: t, h => by simp at h
  | n + 1, a :: t, h => by
    have hl : t.length ≤ n := by simpa using h
    have e1 := hsort_qsortT lt n (t.filter fun c => lt c a) (Nat.le_trans (List.length_filter_le _ _) hl)
    have e2 := hsort_qsortT lt n (t.filter fun c => !lt c a) (Nat.le_trans (List.length_filter_le _ _) hl)
    rw [hsort, qsortT]
    simp only [List.partition_eq_filter_filter]
    show ((hsort lt n (t.filter fun c => lt c a)).bind fun p =>
      (hsort lt n (t.filter fun c => !lt c a)).map fun q => p ++ a :: q) = _
    rw [e1, e2]
    rfl

theorem casesLoopC_eq : ∀ (ces : List SCase) (saw : S) (sawL : List Nat) (acc : List SCase), SawOf saw sawL →
    casesLoopC ces saw acc = qsortT (fun a b => decide (a.c < b.c)) (casesAcc ces sawL acc)
  | [], _, _, _, _ => rfl
  | x :: t, saw, sawL, acc, h => by
    unfold casesLoopC casesAcc
    by_cases hx : x.c ∈ sawL
    · rw [if_pos ((h x.c).2 hx), if_pos hx]
      exact casesLoopC_eq t saw sawL acc h
    · rw [if_neg (fun e => hx ((h x.c).1 e)), if_neg hx]
      exact casesLoopC_eq t _ _ _ (h.put x.c)

/-- **`cases` of the model is the Nock's**: the sort never runs out of the fuel `casesOf` gives it. -/
theorem casesOf_eq (ces : List SCase) : casesOf ces = some (casesC S ces) := by
  unfold casesOf casesC
  rw [casesLoopC_eq ces (HoonSet.empty : S) [] [] SawOf.empty]
  exact hsort_qsortT _ _ _ (Nat.le_refl _)

theorem qsortT_ne_nil {α : Type} (lt : α → α → Bool) (L : List α) (h : L ≠ []) : qsortT lt L ≠ [] := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => rw [qsortT]; simp

theorem casesAcc_ne_nil : ∀ (ces : List SCase) (saw : List Nat) (acc : List SCase), acc ≠ [] →
    casesAcc ces saw acc ≠ []
  | [], _, _, h => h
  | x :: t, saw, acc, h => by
    unfold casesAcc
    split
    · exact casesAcc_ne_nil t saw acc h
    · exact casesAcc_ne_nil t _ _ (by simp)

/-- `cases` of a list that is not empty is not empty (so `(sub (mul 2 (lent cas)) 2)` does not crash). -/
theorem casesC_ne_nil (x : SCase) (t : List SCase) : casesC S (x :: t) ≠ [] := by
  unfold casesC
  rw [casesLoopC_eq (x :: t) (HoonSet.empty : S) [] [] SawOf.empty]
  apply qsortT_ne_nil
  unfold casesAcc
  rw [if_neg (by simp)]
  exact casesAcc_ne_nil t _ _ (by simp)

/-! ## The labels of the plain case -/

/-- The trap of `=^  ids  nex`: no value when the fuel runs out. -/
def freshIdsC : Nat → List Nat → Nat → Nat → Option (List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, ids, ned, nex =>
    if ids.length ≥ ned then some (ids, nex) else freshIdsC f (nex :: ids) ned (nex + 1)

theorem freshIdsC_eq : ∀ (f : Nat) (ids : List Nat) (ned nex : Nat), ned < f + ids.length → 0 < f →
    freshIdsC f ids ned nex = some (freshIds f ids ned nex)
  | 0, _, _, _, _, h => absurd h (Nat.lt_irrefl 0)
  | f + 1, ids, ned, nex, h, _ => by
    unfold freshIdsC freshIds
    by_cases hl : ids.length ≥ ned
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl]
      exact freshIdsC_eq f (nex :: ids) ned (nex + 1) (by simp only [List.length_cons]; omega) (by omega)

/-! ## The walk -/

/-- The tagged chain `cs` (four tests or more) at the block `o`: `done` a set. -/
def switchTagC (bl out : BlM) (fuel : Nat) (o : Nat) (cs : List STest) (done : S) : Option (BlM × S) :=
  match cs with
  | [] => none
  | t0 :: tl =>
    let s := t0.s
    let d := t0.d
    let top := t0.y
    let mis := ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss
    let ids := tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss
    let done := ids.foldl HoonSet.put done
    let out := ids.foldl HoonMap.del out
    let cas := casesC S ((t0 :: tl).map fun t => ⟨t.c, t.hit, t.r⟩)
    (stree d mis fuel cas ids out).bind fun (nb, nf, _, nout) =>
    let out := HoonMap.put nout top ⟨[], Pole.hed s d :: nb, nf⟩
    (HoonMap.get bl o).map fun b =>
    (HoonMap.put out o { b with fin := Termin.clq s ⟨[], top⟩ ⟨[], mis⟩ }, done)

/-- The plain chain `ps` (four tests or more) at the block `o`: `done` a set, the `+sub` of `ned` with its
crash, the trap of the labels with its fuel. -/
def switchPlainC (bl out : BlM) (fuel : Nat) (o : Nat) (ps : List (Nat × SPlain)) (done : S) (nex : Nat) :
    Option (BlM × S × Nat) :=
  match ps with
  | [] => none
  | p0 :: pl =>
    let d := p0.2.d
    let mis := ((p0 :: pl).getLast (List.cons_ne_nil _ _)).2.miss
    let old := pl.map Prod.fst
    let done := old.foldl HoonSet.put done
    let out := old.foldl HoonMap.del out
    let cas := casesC S ((p0 :: pl).map fun t => ⟨t.2.c, t.2.hit, t.2.r⟩)
    if 2 * cas.length < 2 then none else
    let ned := 2 * cas.length - 2
    (freshIdsC (ned + 1) (old.take ned) ned nex).bind fun (ids, nex) =>
    (stree d mis fuel cas ids out).bind fun (nb, nf, _, nout) =>
    (HoonMap.get bl o).map fun b =>
    let bod := b.body.filter fun op => match op with
      | Pole.imm _ dd => !(dd = p0.2.r)
      | _ => true
    (HoonMap.put nout o ⟨b.par, bod ++ nb, nf⟩, done, nex)

/-- The walk of `+switch-chains` over `topo`: `done` a set, the counts through `u`. -/
def switchWalkC (u : Nat → Nat) (bl : BlM) (rev : RevM) (fuel : Nat) :
    List Nat → BlM → S → Nat → Option BlM
  | [], out, _, _ => some out
  | o :: rest, out, done, nex =>
    if o ∈ HoonSet.toList done then switchWalkC u bl rev fuel rest out done nex else
    (chainOfU u bl rev fuel o).bind fun cs =>
    if cs.length ≥ 4 then
      (switchTagC bl out fuel o cs done).bind fun (out, done) => switchWalkC u bl rev fuel rest out done nex
    else
    (plainsOfU u bl rev fuel o).bind fun ps =>
    if ps.length < 4 then switchWalkC u bl rev fuel rest out done nex else
    (switchPlainC bl out fuel o ps done nex).bind fun (out, done, nex) =>
      switchWalkC u bl rev fuel rest out done nex

theorem SawOf.gas {s : S} {l : List Nat} (h : SawOf s l) (ids : List Nat) :
    SawOf (ids.foldl HoonSet.put s) (ids ++ l) := by
  intro x
  rw [mem_foldl_putS, List.mem_append, h x, or_comm]

/-- The tagged chain of the Nock against the model's: the same blocks, the same members of `done`. -/
theorem switchTagC_rel (bl out : BlM) (fuel o : Nat) (cs : List STest) {done : S} {doneL : List Nat}
    (h : SawOf done doneL) :
    (switchTagC bl out fuel o cs done = none ∧ switchTag bl out fuel o cs doneL = none) ∨
    ∃ out' d' dL', switchTagC bl out fuel o cs done = some (out', d') ∧
      switchTag bl out fuel o cs doneL = some (out', dL') ∧ SawOf d' dL' := by
  cases cs with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons t0 tl =>
    unfold switchTagC switchTag
    simp only [casesOf_eq (S := S), Option.bind_some]
    cases stree t0.d ((t0 :: tl).getLast (List.cons_ne_nil _ _)).miss fuel
        (casesC S ((t0 :: tl).map fun t => ⟨t.c, t.hit, t.r⟩))
        (tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss)
        ((tl.map STest.y ++ (t0 :: tl).dropLast.map STest.miss).foldl HoonMap.del out) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some r =>
      obtain ⟨nb, nf, rids, nout⟩ := r
      simp only [Option.bind_some]
      cases HoonMap.get bl o with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some b => exact Or.inr ⟨_, _, _, rfl, rfl, h.gas _⟩

/-- The plain chain of the Nock against the model's. -/
theorem switchPlainC_rel (bl out : BlM) (fuel o : Nat) (ps : List (Nat × SPlain)) (nex : Nat) {done : S}
    {doneL : List Nat} (h : SawOf done doneL) :
    (switchPlainC bl out fuel o ps done nex = none ∧ switchPlain bl out fuel o ps doneL nex = none) ∨
    ∃ out' d' dL' nex', switchPlainC bl out fuel o ps done nex = some (out', d', nex') ∧
      switchPlain bl out fuel o ps doneL nex = some (out', dL', nex') ∧ SawOf d' dL' := by
  cases ps with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons p0 pl =>
    unfold switchPlainC switchPlain
    simp only [casesOf_eq (S := S), Option.bind_some]
    have hne := casesC_ne_nil (S := S) (⟨p0.2.c, p0.2.hit, p0.2.r⟩ : SCase)
      (pl.map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))
    have hlen : ¬ 2 * (casesC S ((p0 :: pl).map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase))).length < 2 := by
      rw [List.map_cons]
      have := List.length_pos_iff.mpr hne
      omega
    rw [if_neg hlen]
    rw [freshIdsC_eq _ _ _ _ (by omega) (by omega)]
    simp only [Option.bind_some]
    generalize freshIds _ _ _ nex = fr
    obtain ⟨ids, nex'⟩ := fr
    simp only []
    cases stree p0.2.d ((p0 :: pl).getLast (List.cons_ne_nil _ _)).2.miss fuel
        (casesC S ((p0 :: pl).map fun t => ⟨t.2.c, t.2.hit, t.2.r⟩)) ids
        ((pl.map Prod.fst).foldl HoonMap.del out) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some r =>
      obtain ⟨nb, nf, rids, nout⟩ := r
      simp only [Option.bind_some]
      cases HoonMap.get bl o with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some b => exact Or.inr ⟨_, _, _, _, rfl, rfl, h.gas _⟩

/-- **The walk of the Nock is the model's walk**, from a set with the members of the model's list. -/
theorem switchWalkC_eq (bl : BlM) (rev : RevM) (fuel : Nat) : ∀ (topo : List Nat) (out : BlM) (done : S)
    (doneL : List Nat) (nex : Nat), SawOf done doneL →
    switchWalkC (usesOf bl) bl rev fuel topo out done nex = switchWalk bl rev fuel topo out doneL nex
  | [], _, _, _, _, _ => rfl
  | o :: rest, out, done, doneL, nex, h => by
    unfold switchWalkC switchWalk
    by_cases ho : o ∈ doneL
    · rw [if_pos ((h o).2 ho), if_pos ho]
      exact switchWalkC_eq bl rev fuel rest out done doneL nex h
    · rw [if_neg (fun e => ho ((h o).1 e)), if_neg ho, ← chainOf_U]
      cases chainOf bl rev fuel o with
      | none => rfl
      | some cs =>
        simp only [Option.bind_some]
        by_cases hc : cs.length ≥ 4
        · rw [if_pos hc, if_pos hc]
          rcases switchTagC_rel bl out fuel o cs h with ⟨e1, e2⟩ | ⟨out', d', dL', e1, e2, h'⟩
          · rw [e1, e2]; rfl
          · rw [e1, e2]
            exact switchWalkC_eq bl rev fuel rest out' d' dL' nex h'
        · rw [if_neg hc, if_neg hc, ← plainsOf_U]
          cases plainsOf bl rev fuel o with
          | none => rfl
          | some ps =>
            simp only [Option.bind_some]
            by_cases hp : ps.length < 4
            · rw [if_pos hp, if_pos hp]
              exact switchWalkC_eq bl rev fuel rest out done doneL nex h
            · rw [if_neg hp, if_neg hp]
              rcases switchPlainC_rel bl out fuel o ps nex h with ⟨e1, e2⟩ | ⟨out', d', dL', nex', e1, e2, h'⟩
              · rw [e1, e2]; rfl
              · rw [e1, e2]
                exact switchWalkC_eq bl rev fuel rest out' d' dL' nex' h'

end sets

/-! ## `nex` and the gate -/

/-- The step of the roll of `nex` (bell `^8`): `|=([o=@uwoo m=@uwoo] ?:((gte o m) +(o) m))`. -/
def nexStepC (m o : Nat) : Nat := if o ≥ m then o + 1 else m

/-- The roll of `nex` over a list of labels: `|=([o=@uwoo m=@uwoo] ?:((gte o m) `@uwoo`+(o) m))`. -/
def nexRollC (keys : List Nat) : Nat := keys.foldl (fun m o => if o ≥ m then o + 1 else m) 0

/-- The roll of `nex` does not read the order of its list. -/
theorem nexRollC_perm {l l' : List Nat} (h : l.Perm l') : nexRollC l = nexRollC l' := by
  unfold nexRollC
  apply h.foldl_eq'
  intro x _ y _ z
  have e : ∀ m o : Nat, (if o ≥ m then o + 1 else m) = max m (o + 1) := fun m o => by split <;> omega
  simp only [e]
  omega

/-- **`nex` over the tap of the key set is the model's `nexOf`.** -/
theorem nexRollC_tap (bl : BlM) : nexRollC ((keySetC bl).tap.map Prod.fst) = nexOf bl := by
  show _ = nexRollC (Opt.MapKeys.keys bl)
  apply nexRollC_perm
  rw [List.perm_ext_iff_of_nodup (cs_tap_nodup _) (Opt.MapKeys.nodup bl)]
  intro k
  rw [mem_cs_tap, mem_keySetC, Opt.MapKeys.mem_keys]

/-- **`+switch-chains` as the Nock of the pill computes it**, with the model's fuel (of `+bb-topo`, `chain-of`,
`plains-of`, `tree`). -/
noncomputable def switchChainsC (fuel : Nat) (bl : BlM) : Option BlM :=
  (bbTopoC LS fuel bl).bind fun topo =>
  switchWalkC (S := LS) (useCnt (usesC bl)) bl (revCfgC bl (syL topo)) fuel topo bl HoonSet.empty
    (nexRollC ((keySetC bl).tap.map Prod.fst))

/-- **The Nock's `+switch-chains` IS the driver's pass**, on blocks with no `%lti`. -/
theorem switchChainsC_eq (sfuel : Nat) (bl : BlM) (h : Opt.NoLti bl) :
    switchChainsC sfuel bl = (Total.passesH sfuel).switch bl := by
  show _ = switchChains sfuel bl
  unfold switchChainsC switchChains
  rw [bbTopoC_eq sfuel bl h, usesC_eq bl h, nexRollC_tap]
  cases Opt.bbTopo sfuel bl with
  | none => rfl
  | some topo =>
    simp only [Option.bind_some]
    rw [revSy_eq h topo]
    exact switchWalkC_eq bl _ sfuel topo bl HoonSet.empty [] _ SawOf.empty

end Link
end Formalization

#print axioms Formalization.Link.usesC_eq
#print axioms Formalization.Link.switchWalkC_eq
#print axioms Formalization.Link.switchChainsC_eq
