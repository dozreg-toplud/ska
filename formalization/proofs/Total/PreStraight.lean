import proofs.Total.PreGraph
import proofs.Total.FinStraight

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# From the blocks behind `+kerf` to `OptPre` of the straight

`+to-straight` of the need `[%this sub]` at the block `o` of `+kerf`:

* **`toStraightF_spec`**: what it returns is the fold of the renaming path (`renameBlocks`) at the renaming
  `renReg sub 1 ∘ unproxy cond`, on both of its paths: with no proxy `unproxy cond` is the identity, with proxies the
  map path (`mapBlocks`) at `run = &` does not move its state and renames by the same function (`mapBlocks_eq`).
* **`renameBlocks_get`**: the block of the output at a label, as a function of the label.
* **`chase_chain`**: a chased jump is the end of a `Chain` (`PreGraph.lean`) of the raw blocks, at a kept block.
* **`MidOpt g o sub`**: the clauses `GLoc` and `GInv` of the blocks behind `+kerf`, proxies read as their bases,
  entered at `o`, with the one register `sub` given from outside.
* **`straight_optOK`**: `MidOpt` and `StraightPre` (the statics, `FinStraight.lean`) give `OptPre` of the straight (`OptOK` less the clause on products in parts, which
  `unaryOpt_of` adds).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs jmpRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-! ## The map path at `run = &` is the renaming path -/

/-- A step of the map path that does not move the state and gives `a`. -/
def IsP {α : Type} (m : RM TM α) (a : α) : Prop := ∀ st, m st = some (a, st)

/-- A step of the map path that does not move the state and gives `x`, or fails. -/
def OptP {α : Type} (m : RM TM α) (x : Option α) : Prop := ∀ st, m st = x.map fun a => (a, st)

theorem IsP.pure {α : Type} {a b : α} (h : a = b) : IsP (Pure.pure a : RM TM α) b := fun st => by subst h; rfl

theorem IsP.bind {α β : Type} {m : RM TM α} {f : α → RM TM β} {a : α} {b : β} (hm : IsP m a)
    (hf : ∀ x, x = a → IsP (f x) b) : IsP (m >>= f) b := by
  intro st
  have e : (m >>= f) st = (m st >>= fun p => match p with | (a, s) => f a s) := rfl
  rw [e, hm st]
  exact hf a rfl st

theorem IsP.optP {α : Type} {m : RM TM α} {a : α} (h : IsP m a) : OptP m (some a) := fun st => h st

theorem OptP.bind {α β : Type} {m : RM TM α} {f : α → RM TM β} {x : Option α} {g : α → Option β}
    (hm : OptP m x) (hf : ∀ a, OptP (f a) (g a)) : OptP (m >>= f) (x.bind g) := by
  intro st
  have e : (m >>= f) st = (m st >>= fun p => match p with | (a, s) => f a s) := rfl
  rw [e, hm st]
  cases x with
  | none => rfl
  | some a => exact hf a st

theorem OptP.congr {α : Type} {m : RM TM α} {x y : Option α} (h : OptP m x) (e : x = y) : OptP m y := e ▸ h

theorem optP_lift {α : Type} (x : Option α) : OptP (liftR x : RM TM α) x := fun st => rfl

theorem isP_mapM {α β : Type} {f : α → RM TM β} {g : α → β} (hf : ∀ a, IsP (f a) (g a)) :
    ∀ l : List α, IsP (l.mapM f) (l.map g)
  | [] => by rw [List.mapM_nil]; exact IsP.pure rfl
  | a :: r => by
    rw [List.mapM_cons]
    exact IsP.bind (hf a) fun _ h1 => IsP.bind (isP_mapM hf r) fun _ h2 => IsP.pure (by subst h1; subst h2; rfl)

section Rewrite
variable {rr : Nat → RM TM Nat} {ρ : Nat → Nat} (hrr : ∀ r, IsP (rr r) (ρ r))
include hrr

theorem isP_par (v : List Nat) : IsP (rewritePar rr v) (v.map ρ) := isP_mapM hrr v

theorem isP_op (p : Pole) : IsP (rewriteOp rr p) (renPole ρ p) := by
  cases p <;> (rw [rewriteOp]; repeat (first
    | exact IsP.pure (by subst_vars; rfl)
    | exact hrr _
    | exact isP_par hrr _
    | apply IsP.bind
    | intro _ _))

theorem isP_body (bod : List Pole) : IsP (rewriteBody rr bod) (bod.map (renPole ρ)) := isP_mapM (isP_op hrr) bod

theorem isP_args (j : Jmp) : IsP (rewriteArgs rr j) (renJmp ρ j) := by
  unfold rewriteArgs
  split
  · rename_i h
    refine IsP.pure ?_
    rcases j with ⟨args, there⟩
    simp only at h
    subst h
    rfl
  · refine IsP.bind (isP_mapM (g := Option.map ρ) (fun a => ?_) _) (fun _ h => IsP.pure (by subst h; rfl))
    cases a with
    | none => exact IsP.pure rfl
    | some r => exact IsP.bind (hrr r) fun _ h => IsP.pure (by subst h; rfl)

theorem optP_jump (bs : TM Blob) (j : Jmp) :
    OptP (rewriteJump rr bs j) ((chase bs true j).bind fun j' => some (renJmp ρ j')) :=
  OptP.bind (optP_lift _) fun a => (isP_args hrr a).optP

theorem optP_hop (bs : TM Blob) (j : Jmp) :
    OptP (rewriteHop rr bs j) ((chase bs false j).bind fun j' => some (renJmp ρ j')) :=
  OptP.bind (optP_lift _) fun a => (isP_args hrr a).optP

theorem optP_fin (bs : TM Blob) (fin : Termin) : OptP (rewriteFin rr bs fin) (chaseFin bs ρ fin) := by
  cases fin with
  | clq s z o =>
    exact (OptP.bind (hrr s).optP fun s1 => OptP.bind (optP_jump hrr bs z) fun z1 =>
      OptP.bind (optP_jump hrr bs o) fun o1 => (IsP.pure (rfl : Termin.clq s1 z1 o1 = _)).optP).congr
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | eqq l r z o =>
    exact (OptP.bind (hrr l).optP fun l1 => OptP.bind (hrr r).optP fun r1 =>
      OptP.bind (optP_jump hrr bs z) fun z1 =>
      OptP.bind (optP_jump hrr bs o) fun o1 => (IsP.pure (rfl : Termin.eqq l1 r1 z1 o1 = _)).optP).congr
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | brn s z o =>
    exact (OptP.bind (hrr s).optP fun s1 => OptP.bind (optP_jump hrr bs z) fun z1 =>
      OptP.bind (optP_jump hrr bs o) fun o1 => (IsP.pure (rfl : Termin.brn s1 z1 o1 = _)).optP).congr
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | brz s z o =>
    exact (OptP.bind (hrr s).optP fun s1 => OptP.bind (optP_jump hrr bs z) fun z1 =>
      OptP.bind (optP_jump hrr bs o) fun o1 => (IsP.pure (rfl : Termin.brz s1 z1 o1 = _)).optP).congr
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | hop t =>
    exact (OptP.bind (optP_hop hrr bs t) fun t1 => (IsP.pure (rfl : Termin.hop t1 = _)).optP).congr
      (by simp only [chaseFin]; cases chase bs false t <;> rfl)
  | jmp a v => exact (OptP.bind (isP_par hrr v).optP fun v1 => (IsP.pure (rfl : Termin.jmp a v1 = _)).optP)
  | jmf a v n => exact (OptP.bind (isP_par hrr v).optP fun v1 => (IsP.pure (rfl : Termin.jmf a v1 n = _)).optP)
  | jsp a s => exact (OptP.bind (hrr s).optP fun s1 => (IsP.pure (rfl : Termin.jsp a s1 = _)).optP)
  | jsf a s n => exact (OptP.bind (hrr s).optP fun s1 => (IsP.pure (rfl : Termin.jsf a s1 n = _)).optP)
  | don s => exact (OptP.bind (hrr s).optP fun s1 => (IsP.pure (rfl : Termin.don s1 = _)).optP)
  | dox v n =>
    have key : ∀ v1 : List Nat, OptP (if v1 = [] then liftR Option.none else pure (Termin.dox v1 n) : RM TM Termin)
        (if v1 = [] then Option.none else some (Termin.dox v1 n)) := fun v1 => by
      by_cases h : v1 = []
      · rw [if_pos h, if_pos h]; exact optP_lift _
      · rw [if_neg h, if_neg h]; exact (IsP.pure rfl).optP
    exact (OptP.bind (isP_par hrr v).optP key).congr (by cases v <;> rfl)
  | bom x =>
    cases x with
    | none => exact (IsP.pure rfl).optP
    | some x =>
      exact (OptP.bind (optP_lift (chase bs true ⟨[], x⟩)) fun j =>
        (IsP.pure (rfl : Termin.bom (some j.there) = _)).optP)
  | lti n s z o => exact fun st => rfl

theorem optP_blob (bs : TM Blob) (b : Blob) : OptP (rewriteBlob rr bs b)
    ((chaseFin bs ρ b.fin).map fun fin => ⟨b.par.map ρ, b.body.map (renPole ρ), fin⟩) :=
  (OptP.bind (isP_par hrr b.par).optP fun par1 => OptP.bind (isP_body hrr b.body).optP fun body1 =>
    OptP.bind (optP_fin hrr bs b.fin) fun fin1 => (IsP.pure (rfl : (⟨par1, body1, fin1⟩ : Blob) = _)).optP).congr
    (by cases chaseFin bs ρ b.fin <;> rfl)

end Rewrite

/-- A fold over pairs whose second part does not move is the fold over the first parts. -/
theorem foldl_map_fst {α β σ : Type} (f : β × σ → α → Option (β × σ)) (g : β → α → Option β) (s : σ)
    (h : ∀ b a, f (b, s) a = (g b a).map fun x => (x, s)) : ∀ (l : List α) (acc : Option β),
    (l.foldl (fun acc a => acc.bind fun x => f x a) (acc.map fun x => (x, s))).map Prod.fst =
      l.foldl (fun acc a => acc.bind fun b => g b a) acc
  | [], acc => by cases acc <;> rfl
  | a :: l, acc => by
    rw [List.foldl_cons, List.foldl_cons]
    have e : ((acc.map fun x => (x, s)).bind fun x => f x a) = (acc.bind fun b => g b a).map fun x => (x, s) := by
      cases acc with
      | none => rfl
      | some b => exact h b a
    rw [e]
    exact foldl_map_fst f g s h l _

/-- **The map path at `run = &` is the renaming path** at the function its `+rer` renames by. -/
theorem mapBlocks_eq {rr : Nat → RM TM Nat} {ρ : Nat → Nat} (hrr : ∀ r, IsP (rr r) (ρ r)) (bs : TM Blob)
    (st0 : Nat × TM Nat) : mapBlocks rr bs st0 = renameBlocks bs ρ := by
  unfold mapBlocks renameBlocks
  refine foldl_map_fst (fun x k => (HoonMap.get bs k).bind fun b =>
      if k ≠ 0 ∧ bypassable true b then some (x.1, x.2) else
      (rewriteBlob rr bs b x.2).map fun y => (HoonMap.put x.1 k y.1, y.2))
    (fun new k => (HoonMap.get bs k).bind fun b => (keepBlock bs ρ k b).map fun kb =>
      match kb with
      | Option.none => new
      | some b1 => HoonMap.put new k b1) st0 (fun new k => ?_) _ (some (HoonMap.empty : TM Blob))
  cases hb : HoonMap.get bs k with
  | none => rfl
  | some b =>
    simp only [Option.bind_some, keepBlock]
    split
    · rfl
    · rw [optP_blob hrr bs b st0]
      cases chaseFin bs ρ b.fin <;> rfl

/-! ## The fold of the renaming path, as a function of the label -/

theorem foldl_bind_none' {α β : Type} (f : β → α → Option β) : ∀ l : List α,
    l.foldl (fun acc a => acc.bind fun x => f x a) none = none
  | [] => rfl
  | _ :: l => by rw [List.foldl_cons]; exact foldl_bind_none' f l

theorem fold_put_spec (f : Nat → Option (Option Blob)) : ∀ (l : List Nat) (m0 m : TM Blob),
    l.foldl (fun acc k => acc.bind fun new => (f k).map fun kb =>
      match kb with
      | Option.none => new
      | some b1 => HoonMap.put new k b1) (some m0) = some m →
    ∀ k, (k ∉ l → HoonMap.get m k = HoonMap.get m0 k) ∧
      (k ∈ l → ∃ kb, f k = some kb ∧ HoonMap.get m k = match kb with
        | some b1 => some b1
        | Option.none => HoonMap.get m0 k)
  | [], m0, m, h => by
    cases h
    exact fun k => ⟨fun _ => rfl, fun hk => by cases hk⟩
  | a :: l, m0, m, h => by
    rw [List.foldl_cons] at h
    cases hf : f a with
    | none =>
      rw [Option.bind_some, hf] at h
      rw [show (Option.map _ (none : Option (Option Blob))) = none from rfl, foldl_bind_none'] at h
      cases h
    | some kb =>
      rw [Option.bind_some, hf, Option.map_some] at h
      have ih := fold_put_spec f l _ m h
      intro k
      have hm1 : ∀ k', k' ≠ a → HoonMap.get (match kb with
          | Option.none => m0
          | some b1 => HoonMap.put m0 a b1) k' = HoonMap.get m0 k' := by
        intro k' hk'
        cases kb with
        | none => rfl
        | some b1 => simp only; rw [HoonMap.get_put, ite_eq_right hk']
      have hma : HoonMap.get (match kb with
          | Option.none => m0
          | some b1 => HoonMap.put m0 a b1) a = match kb with
          | some b1 => some b1
          | Option.none => HoonMap.get m0 a := by
        cases kb with
        | none => rfl
        | some b1 => simp only; rw [HoonMap.get_put, ite_eq_left rfl]
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have hka : k ≠ a := fun e => hk (e ▸ List.mem_cons_self)
        have hkl : k ∉ l := fun e => hk (List.mem_cons_of_mem _ e)
        rw [(ih k).1 hkl, hm1 k hka]
      · by_cases hkl : k ∈ l
        · obtain ⟨kb', hkb', hg⟩ := (ih k).2 hkl
          refine ⟨kb', hkb', ?_⟩
          rw [hg]
          cases kb' with
          | some b1 => rfl
          | none =>
            simp only
            by_cases hka : k = a
            · subst hka
              rw [hf] at hkb'
              cases hkb'
              exact hma
            · exact hm1 k hka
        · have hka : k = a := by
            rcases List.mem_cons.mp hk with e | e
            · exact e
            · exact absurd e hkl
          subst hka
          exact ⟨kb, hf, by rw [(ih k).1 hkl]; exact hma⟩

/-- **The block of the renaming path at a label.** -/
theorem renameBlocks_get {bs new : TM Blob} {ren : Nat → Nat} (h : renameBlocks bs ren = some new) (k : Nat) :
    (HoonMap.get bs k = none → HoonMap.get new k = none) ∧
    (∀ b, HoonMap.get bs k = some b → ∃ kb, keepBlock bs ren k b = some kb ∧ HoonMap.get new k = kb) := by
  have e : renameBlocks bs ren = (HoonMapKeys.keys bs).foldl (fun acc k => acc.bind fun new =>
      ((HoonMap.get bs k).bind (keepBlock bs ren k)).map fun kb =>
        match kb with
        | Option.none => new
        | some b1 => HoonMap.put new k b1) (some HoonMap.empty) := by
    unfold renameBlocks
    congr 1
    funext acc k
    cases acc with
    | none => rfl
    | some new =>
      simp only [Option.bind_some]
      cases HoonMap.get bs k <;> rfl
  rw [e] at h
  have S := fold_put_spec _ _ _ _ h k
  refine ⟨fun hn => ?_, fun b hb => ?_⟩
  · have hk : k ∉ HoonMapKeys.keys bs := fun hm => by
      have := (HoonMapKeys.mem_keys bs k).mp hm
      rw [hn] at this
      cases this
    rw [S.1 hk]
    exact HoonMap.get_empty k
  · have hk : k ∈ HoonMapKeys.keys bs := (HoonMapKeys.mem_keys bs k).mpr (by rw [hb]; rfl)
    obtain ⟨kb, hkb, hg⟩ := S.2 hk
    rw [hb, Option.bind_some] at hkb
    refine ⟨kb, hkb, ?_⟩
    rw [hg]
    cases kb with
    | some b1 => rfl
    | none => exact HoonMap.get_empty k

/-! ## `+to-straight` of `[%this sub]` -/

theorem isP_rer (cond : TM (Nat × List Nat)) (proxies : Bool) (ren : Nat → Nat) (r : Nat) :
    IsP (rer cond proxies true ren r) (ren (if proxies then unproxy cond r else r)) := by
  intro st
  simp [rer]

theorem unproxy_id {cond : TM (Nat × List Nat)} (h : hasProxies cond = false) (r : Nat) : unproxy cond r = r := by
  unfold unproxy
  cases hc : HoonMap.get cond r with
  | none => rfl
  | some e =>
    have hk : r ∈ HoonMapKeys.keys cond := (HoonMapKeys.mem_keys cond r).mpr (by rw [hc]; rfl)
    unfold hasProxies at h
    cases hl : HoonMapKeys.keys cond with
    | nil => rw [hl] at hk; cases hk
    | cons a l => rw [hl] at h; simp at h

/-- **What `+to-straight` of `[%this sub]` returns**: one argument, and the fold of the renaming path at
`renReg sub 1 ∘ unproxy cond`, on the blocks with the block `o` moved to 0. -/
theorem toStraightF_spec {cond : TM (Nat × List Nat)} {blocks : TM Blob} {sub o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks (Need.this sub) o = some str) :
    ∃ start, HoonMap.get blocks o = some start ∧ str.nargs = 1 ∧
      renameBlocks (HoonMap.put (HoonMap.del blocks o) 0 start) (fun r => renReg sub 1 (unproxy cond r)) =
        some str.blocks := by
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    refine ⟨start, rfl, ?_⟩
    have hrun : isRun (flattenNeed (Need.this sub)) sub 0 = true := by
      simp [flattenNeed, isRun]
    have hlen : (flattenNeed (Need.this sub)).length = 1 := rfl
    have hhd : (flattenNeed (Need.this sub)).headD 0 = sub := rfl
    simp only [hs, Option.bind_some, hrun, hlen, hhd, Bool.true_and] at h
    have hin : rewriteInput (rer cond (hasProxies cond) true (renReg sub 1)) (Need.this sub) (0, HoonMap.empty) =
        some (NeedOrd.this, (0, HoonMap.empty)) := by
      unfold rewriteInput
      rw [ite_eq_left rfl]
      have := (IsP.bind (isP_rer cond (hasProxies cond) (renReg sub 1) sub)
        (fun _ _ => IsP.pure (rfl : NeedOrd.this = NeedOrd.this))) (0, (HoonMap.empty : TM Nat))
      exact this
    rw [hin] at h
    simp only [Option.bind_some, countArgs] at h
    cases hp : hasProxies cond with
    | false =>
      rw [hp] at h
      simp only [Bool.not_false, ite_true] at h
      obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl, ?_⟩
      have e : (fun r => renReg sub 1 (unproxy cond r)) = renReg sub 1 := by
        funext r; rw [unproxy_id hp]
      rw [e]; exact hnew
    | true =>
      rw [hp] at h
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
      obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl, ?_⟩
      rw [mapBlocks_eq (ρ := fun r => renReg sub 1 (unproxy cond r)) (fun r => by
        have := isP_rer cond true (renReg sub 1) r
        simpa using this)] at hnew
      exact hnew

/-! ## A chased jump is the end of a chain -/

theorem bypassable_iff {br : Bool} {b : Blob} : bypassable br b = true ↔
    b.par = [] ∧ b.body = [] ∧ ∃ t, b.fin = Termin.hop t ∧ (br = true → t.args = []) := by
  rcases b with ⟨par, body, fin⟩
  cases par <;> cases body <;> cases fin <;> cases br <;> simp [bypassable]

theorem bypassable_weak {br : Bool} {b : Blob} (h : bypassable true b = true) : bypassable br b = true := by
  obtain ⟨h1, h2, t, h3, h4⟩ := bypassable_iff.mp h
  exact bypassable_iff.mpr ⟨h1, h2, t, h3, fun _ => h4 rfl⟩

/-- **A chased jump**: the end of a chain of the raw blocks, at a block that the fold keeps, which is not the entry
and not at label 0. -/
theorem chase_chain {g : Comp.Gen TM} {o : Nat} (h : StraightPre g o) {bs : TM Blob}
    (hbs : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get g.blocks k) (br : Bool) (rank : Nat → Nat)
    (hr : ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) :
    ∀ (n : Nat) (j jc : Jmp) (b : Blob), rank j.there < n → HoonMap.get g.blocks j.there = some b → j.there ≠ o →
      chase bs br j = some jc →
      Chain (HoonMap.get g.blocks) br j jc ∧ jc.there ≠ 0 ∧ jc.there ≠ o ∧
        ∃ bc, HoonMap.get g.blocks jc.there = some bc ∧ bypassable true bc = false
  | 0, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, j, jc, b, hn, hb, hjo, hc => by
    have hj0 : j.there ≠ 0 := fun e => by rw [e, h.zero] at hb; cases hb
    have hb' : HoonMap.get bs j.there = some b := by rw [hbs _ hj0 hjo]; exact hb
    have stop : jc = j → bypassable br b = false →
        Chain (HoonMap.get g.blocks) br j jc ∧ jc.there ≠ 0 ∧ jc.there ≠ o ∧
          ∃ bc, HoonMap.get g.blocks jc.there = some bc ∧ bypassable true bc = false := by
      intro e hby
      subst e
      refine ⟨Chain.stop _, hj0, hjo, b, hb, ?_⟩
      cases hbt : bypassable true b with
      | false => rfl
      | true => rw [bypassable_weak hbt] at hby; cases hby
    rw [chase.eq_1] at hc
    simp only [hb', Option.bind_eq_bind, Option.bind_some] at hc
    cases hf : b.fin with
    | hop t =>
      rw [hf] at hc
      by_cases hby : bypassable br b = true
      · simp only [hby, ite_true] at hc
        by_cases ha : j.args = []
        · rw [ite_eq_left ha] at hc
          have ht : t.there ∈ finTargets b.fin := by rw [hf]; simp [finTargets]
          obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp (h.chase.tgt _ b hb t.there ht)
          obtain ⟨hch, h0, ho, hk⟩ := chase_chain h hbs br rank hr n t jc b2
            (Nat.lt_of_lt_of_le (hr _ b hb _ ht) (Nat.le_of_lt_succ hn)) hb2
            (h.entry _ b hb (false, t) (by rw [hf]; simp [chaseJmps])) hc
          obtain ⟨h1, h2, t', h3, h4⟩ := bypassable_iff.mp hby
          rw [hf] at h3
          cases h3
          exact ⟨Chain.step hb h1 h2 hf ha h4 hch, h0, ho, hk⟩
        · rw [ite_eq_right ha] at hc; cases hc
      · simp only [hby, Bool.false_eq_true, ite_false] at hc
        exact stop (Option.some.inj hc).symm (by simpa using hby)
    | clq s z o' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | eqq l r z o' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | brn s z o' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | brz s z o' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | lti n' s z o' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | jmp a v => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | jmf a v n' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | jsp a s => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | jsf a s n' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | don s => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | dox v n' => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])
    | bom x => rw [hf] at hc; exact stop (Option.some.inj hc).symm (by cases hx : bypassable br b <;> simp_all [bypassable_iff])

/-! ## The shape of a chased end -/

theorem getJmps_targets {fin : Termin} {j : Jmp} (hj : j ∈ getJmps fin) : j.there ∈ finTargets fin := by
  cases fin with
  | clq s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | eqq l q z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | brn s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | brz s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | lti n s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finTargets]
  | hop t => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; simp [finTargets]
  | jmp a v => simp [getJmps] at hj
  | jmf a v n => simp [getJmps] at hj
  | jsp a s => simp [getJmps] at hj
  | jsf a s n => simp [getJmps] at hj
  | don s => simp [getJmps] at hj
  | dox v n => simp [getJmps] at hj
  | bom x => simp [getJmps] at hj

theorem getJmps_chaseJmps {fin : Termin} {j : Jmp} (hl : ∀ n s z o, fin ≠ Termin.lti n s z o)
    (hj : j ∈ getJmps fin) : (twoWay fin, j) ∈ chaseJmps fin := by
  cases fin with
  | clq s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [chaseJmps, twoWay]
  | eqq l q z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [chaseJmps, twoWay]
  | brn s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [chaseJmps, twoWay]
  | brz s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [chaseJmps, twoWay]
  | lti n s z o => exact absurd rfl (hl n s z o)
  | hop t => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; simp [chaseJmps, twoWay]
  | jmp a v => simp [getJmps] at hj
  | jmf a v n => simp [getJmps] at hj
  | jsp a s => simp [getJmps] at hj
  | jsf a s n => simp [getJmps] at hj
  | don s => simp [getJmps] at hj
  | dox v n => simp [getJmps] at hj
  | bom x => simp [getJmps] at hj

/-- **The end that `+chase-fin` gives**: two-way as the end before; each of its jumps a jump of the end before,
chased in the mode of that end and renamed; each of its registers a register of the end before renamed, or an
argument of one of its jumps; no `%lti`. -/
theorem chaseFin_shape {bs : TM Blob} {ρ : Nat → Nat} {fin fin' : Termin} (hc : chaseFin bs ρ fin = some fin') :
    twoWay fin' = twoWay fin ∧
    (∀ j' ∈ getJmps fin', ∃ j ∈ getJmps fin, ∃ jc, chase bs (twoWay fin) j = some jc ∧ j' = renJmp ρ jc) ∧
    (∀ r ∈ finRegs fin', r ∈ finRegs (renFin ρ fin) ∨ ∃ j' ∈ getJmps fin', some r ∈ j'.args) ∧
    (∀ n s z o', fin' ≠ Termin.lti n s z o') := by
  cases fin with
  | clq s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    refine ⟨rfl, fun j' hj' => ?_, fun r hr => ?_, fun n s z0 o0 e => by cases e⟩
    · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact ⟨z, by simp [getJmps], z', hz, rfl⟩
      · exact ⟨o', by simp [getJmps], o'', ho, rfl⟩
    · simp only [finRegs, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hr | hr
      · exact Or.inl (by simp [finRegs, renFin])
      · exact Or.inr ⟨renJmp ρ z', by simp [getJmps], mem_jmpRegs.mp hr⟩
      · exact Or.inr ⟨renJmp ρ o'', by simp [getJmps], mem_jmpRegs.mp hr⟩
  | brn s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    refine ⟨rfl, fun j' hj' => ?_, fun r hr => ?_, fun n s z0 o0 e => by cases e⟩
    · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact ⟨z, by simp [getJmps], z', hz, rfl⟩
      · exact ⟨o', by simp [getJmps], o'', ho, rfl⟩
    · simp only [finRegs, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hr | hr
      · exact Or.inl (by simp [finRegs, renFin])
      · exact Or.inr ⟨renJmp ρ z', by simp [getJmps], mem_jmpRegs.mp hr⟩
      · exact Or.inr ⟨renJmp ρ o'', by simp [getJmps], mem_jmpRegs.mp hr⟩
  | brz s z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    refine ⟨rfl, fun j' hj' => ?_, fun r hr => ?_, fun n s z0 o0 e => by cases e⟩
    · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact ⟨z, by simp [getJmps], z', hz, rfl⟩
      · exact ⟨o', by simp [getJmps], o'', ho, rfl⟩
    · simp only [finRegs, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hr | hr
      · exact Or.inl (by simp [finRegs, renFin])
      · exact Or.inr ⟨renJmp ρ z', by simp [getJmps], mem_jmpRegs.mp hr⟩
      · exact Or.inr ⟨renJmp ρ o'', by simp [getJmps], mem_jmpRegs.mp hr⟩
  | eqq l q z o' =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨z', hz, o'', ho, rfl⟩ := hc
    refine ⟨rfl, fun j' hj' => ?_, fun r hr => ?_, fun n s z0 o0 e => by cases e⟩
    · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact ⟨z, by simp [getJmps], z', hz, rfl⟩
      · exact ⟨o', by simp [getJmps], o'', ho, rfl⟩
    · simp only [finRegs, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | rfl | hr | hr
      · exact Or.inl (by simp [finRegs, renFin])
      · exact Or.inl (by simp [finRegs, renFin])
      · exact Or.inr ⟨renJmp ρ z', by simp [getJmps], mem_jmpRegs.mp hr⟩
      · exact Or.inr ⟨renJmp ρ o'', by simp [getJmps], mem_jmpRegs.mp hr⟩
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨t', ht, rfl⟩ := hc
    refine ⟨rfl, fun j' hj' => ?_, fun r hr => ?_, fun n s z0 o0 e => by cases e⟩
    · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj'
      subst hj'
      exact ⟨t, by simp [getJmps], t', ht, rfl⟩
    · exact Or.inr ⟨renJmp ρ t', by simp [getJmps], mem_jmpRegs.mp hr⟩
  | jmp a v =>
    simp only [chaseFin, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
  | jmf a v n =>
    simp only [chaseFin, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
  | jsp a s =>
    simp only [chaseFin, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
  | jsf a s n =>
    simp only [chaseFin, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
  | don s =>
    simp only [chaseFin, Option.some.injEq] at hc
    subst hc
    exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
  | dox v n =>
    cases v with
    | nil => simp [chaseFin] at hc
    | cons r0 v =>
      simp only [chaseFin, Option.some.injEq] at hc
      subst hc
      exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
  | bom x =>
    cases x with
    | none =>
      simp only [chaseFin, Option.some.injEq] at hc
      subst hc
      exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => Or.inl hr, fun n s z0 o0 e => by cases e⟩
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨j, -, rfl⟩ := hc
      exact ⟨rfl, fun j' hj' => by simp [getJmps] at hj', fun r hr => by simp [finRegs] at hr,
        fun n s z0 o0 e => by cases e⟩
  | lti n s z o' => simp [chaseFin] at hc

/-! ## Renamings compose; a chain under a renaming -/

theorem renJmp_comp' (f u : Nat → Nat) (j : Jmp) : renJmp f (renJmp u j) = renJmp (fun r => f (u r)) j := by
  rcases j with ⟨args, there⟩
  show Jmp.mk ((args.map (Option.map u)).map (Option.map f)) there = Jmp.mk (args.map (Option.map fun r => f (u r))) there
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

theorem renPole_comp' (f u : Nat → Nat) (p : Pole) : renPole f (renPole u p) = renPole (fun r => f (u r)) p := by
  cases p <;> simp [renPole, List.map_map, Function.comp_def]

theorem renFin_comp' (f u : Nat → Nat) (t : Termin) : renFin f (renFin u t) = renFin (fun r => f (u r)) t := by
  cases t <;> simp [renFin, renJmp_comp', List.map_map, Function.comp_def]

theorem renBlob_comp' (f u : Nat → Nat) (b : Blob) : renBlob f (renBlob u b) = renBlob (fun r => f (u r)) b := by
  rcases b with ⟨par, body, fin⟩
  have e1 : (par.map u).map f = par.map (fun r => f (u r)) := by rw [List.map_map]; rfl
  have e2 : (body.map (renPole u)).map (renPole f) = body.map (renPole fun r => f (u r)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => renPole_comp' f u p)
  show Blob.mk ((par.map u).map f) ((body.map (renPole u)).map (renPole f)) (renFin f (renFin u fin)) = _
  rw [e1, e2, renFin_comp']
  rfl

theorem chain_map (ρ : Nat → Nat) {G : BG} {br : Bool} {j jc : Jmp} (h : Chain G br j jc) :
    Chain (mapG (renBlob ρ) G) br (renJmp ρ j) (renJmp ρ jc) := by
  induction h with
  | stop j => exact Chain.stop _
  | @step j t j' b hb hp hbd hf ha ht _ ih =>
    refine Chain.step (b := renBlob ρ b) (t := renJmp ρ t) ?_ ?_ ?_ ?_ ?_ ?_ ih
    · show (G j.there).map (renBlob ρ) = _
      rw [hb]; rfl
    · simp [renBlob, hp]
    · simp [renBlob, hbd]
    · simp [renBlob, hf, renFin]
    · simp [renJmp, ha]
    · intro e; simp [renJmp, ht e]

theorem GInv.mono {In In' : Nat → Prop} {G : BG} {e : Nat} (h : GInv In G e) (hin : ∀ r, In r → In' r) :
    GInv In' G e :=
  ⟨h.down, h.first, h.once, fun o b i r ho hb hr => (h.reads o b i r ho hb hr).imp id (hin r)⟩

theorem renReg_inj (sub : Nat) : RInj (renReg sub 1) := by
  intro a b h
  unfold renReg at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

/-! ## From the blocks behind `+kerf` to `OptPre` -/

/-- The blocks of a state, every proxy register read as its base, as a function of the label. -/
def unpG (g : Comp.Gen TM) : BG := fun k => (HoonMap.get g.blocks k).map (renBlob (unproxy g.cond))

/-- **What `+to-straight` asks of the state behind `+kerf`** (beyond the statics `StraightPre`): the clauses of
its blocks, proxies read as their bases, entered at the block `o` of `+kerf`, with the one register `sub` of
`+kerf` given from outside. -/
structure MidOpt (g : Comp.Gen TM) (o sub : Nat) : Prop where
  loc : GLoc (unpG g)
  inv : GInv (· = sub) (unpG g) o

/-- **`n-args` of a straight of `+to-straight` is `+count-args` of its need** (by the definition: Hoon
`n-args  (count-args input)`). -/
theorem toStraightF_cnt {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat}
    {str : Straight TM} (h : toStraightF cond blocks ned o = some str) :
    Comp.countArgs str.need = some str.nargs := by
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    simp only [hs, Option.bind_some] at h
    obtain ⟨⟨input, st1⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨nargs, hcnt, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hcnt
    · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hcnt

/-- **`OptPre` of the straight that `+to-straight` of `[%this sub]` returns**, from `MidOpt` of the state it is
called on and the statics. -/
theorem straight_optOK {g : Comp.Gen TM} {o sub : Nat} {str : Straight TM} (hpre : StraightPre g o)
    (hM : MidOpt g o sub) (h : toStraightF g.cond g.blocks (Need.this sub) o = some str) : OptPre str := by
  obtain ⟨start, hs, hn, hren⟩ := toStraightF_spec h
  have hbs := strBs_of hs
  have ho0 : o ≠ 0 := fun e => by rw [e, hpre.zero] at hs; cases hs
  have hbs0 : HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) 0 = some start := by
    rw [HoonMap.get_put, ite_eq_left rfl]
  have hbso : HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) o = none := by
    rw [HoonMap.get_put, ite_eq_right ho0, HoonMap.get_del, ite_eq_left rfl]
  obtain ⟨rank, hr⟩ := hpre.chase.acyc
  -- the blocks renamed, before the chase
  have eK : mapG (renBlob fun r => renReg sub 1 (unproxy g.cond r)) (HoonMap.get g.blocks) =
      mapG (renBlob (renReg sub 1)) (unpG g) := by
    funext k
    show (HoonMap.get g.blocks k).map _ = ((HoonMap.get g.blocks k).map _).map _
    cases HoonMap.get g.blocks k with
    | none => rfl
    | some b => simp only [Option.map_some]; rw [renBlob_comp']
  have I1 : GInv (· < 1) (mapG (renBlob fun r => renReg sub 1 (unproxy g.cond r)) (HoonMap.get g.blocks)) o := by
    rw [eK]
    refine (gInv_ren (renReg_inj sub) hM.inv).mono fun r' hr' => ?_
    obtain ⟨r, e, e'⟩ := hr'
    subst e; subst e'
    simp [renReg]
  have L1 : GLoc (mapG (renBlob fun r => renReg sub 1 (unproxy g.cond r)) (HoonMap.get g.blocks)) := by
    rw [eK]; exact gLoc_ren (renReg_inj sub) hM.loc
  -- a kept block is a block of the output
  have kept_in : ∀ k b, HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k = some b →
      ¬ (k ≠ 0 ∧ bypassable true b = true) → (HoonMap.get str.blocks k).isSome = true := by
    intro k b hb hnot
    obtain ⟨kb, hkb, hg⟩ := (renameBlocks_get hren k).2 b hb
    unfold keepBlock at hkb
    rw [ite_eq_right hnot] at hkb
    obtain ⟨fin', hf, rfl⟩ := Option.map_eq_some_iff.mp hkb
    rw [hg]; rfl
  have raw : ∀ k b, HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k = some b →
      HoonMap.get g.blocks (labOf o k) = some b ∧ (k ≠ 0 → k ≠ o) := by
    intro k b hb
    by_cases k0 : k = 0
    · subst k0
      rw [hbs0] at hb
      cases hb
      exact ⟨by rw [labOf_zero]; exact hs, fun h0 => absurd rfl h0⟩
    · have kno : k ≠ o := fun e => by rw [e, hbso] at hb; cases hb
      rw [hbs.1 k k0 kno] at hb
      exact ⟨by rw [labOf_pos k0]; exact hb, fun _ => kno⟩
  have hC : Chased (mapG (renBlob fun r => renReg sub 1 (unproxy g.cond r)) (HoonMap.get g.blocks))
      (HoonMap.get str.blocks) o := by
    refine ⟨fun k b' hk => ?_, fun m b1 hm hdef => ?_⟩
    · cases hb : HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k with
      | none => rw [(renameBlocks_get hren k).1 hb] at hk; cases hk
      | some b =>
        obtain ⟨kb, hkb, hg⟩ := (renameBlocks_get hren k).2 b hb
        rw [hk] at hg
        subst hg
        unfold keepBlock at hkb
        split at hkb
        · cases hkb
        obtain ⟨fin', hf, e⟩ := Option.map_eq_some_iff.mp hkb
        simp only [Option.some.injEq] at e
        subst e
        obtain ⟨hraw, hko⟩ := raw k b hb
        obtain ⟨s1, s2, s3, s4⟩ := chaseFin_shape hf
        refine ⟨hko, renBlob (fun r => renReg sub 1 (unproxy g.cond r)) b, ?_, rfl, rfl, ?_, ?_, s3, s4⟩
        · show (HoonMap.get g.blocks (labOf o k)).map _ = _
          rw [hraw]; rfl
        · show twoWay fin' = twoWay (renFin _ b.fin)
          rw [twoWay_ren]; exact s1
        · intro j' hj'
          obtain ⟨j, hj, jc, hc, rfl⟩ := s2 j' hj'
          obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp (hpre.chase.tgt _ b hraw j.there (getJmps_targets hj))
          have hjo : j.there ≠ o := hpre.entry _ b hraw (twoWay b.fin, j) (getJmps_chaseJmps (hpre.nolti _ b hraw) hj)
          obtain ⟨hch, h0, hno, bc, hbc, hkept⟩ := chase_chain hpre hbs.1 (twoWay b.fin) rank hr
            (rank j.there + 1) j jc b2 (Nat.lt_succ_self _) hb2 hjo hc
          refine ⟨renJmp (fun r => renReg sub 1 (unproxy g.cond r)) j, ?_, ?_, h0, ?_⟩
          · show _ ∈ getJmps (renFin _ b.fin)
            rw [getJmps_ren]
            exact List.mem_map_of_mem hj
          · show Chain _ (twoWay (renFin _ b.fin)) _ _
            rw [twoWay_ren]
            exact chain_map _ hch
          · refine kept_in jc.there bc ?_ (fun hx => by rw [hx.2] at hkept; cases hkept)
            rw [hbs.1 _ h0 hno]; exact hbc
    · have hm' : (HoonMap.get g.blocks m).map (renBlob fun r => renReg sub 1 (unproxy g.cond r)) = some b1 := hm
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hm'
      have hdb : blockDefs b ≠ [] := fun e => hdef (by rw [blockDefs_ren, e]; rfl)
      have hnb : ¬ bypassable true b = true := fun hby => by
        obtain ⟨h1, h2, -⟩ := bypassable_iff.mp hby
        exact hdb (defless h1 h2)
      have hm0 : m ≠ 0 := fun e => by rw [e, hpre.zero] at hb; cases hb
      by_cases hmo : m = o
      · subst hmo
        rw [hs] at hb
        cases hb
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (kept_in 0 _ hbs0 (fun hx => hx.1 rfl))
        exact ⟨0, b', hb', labOf_zero _⟩
      · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp
          (kept_in m b (by rw [hbs.1 m hm0 hmo]; exact hb) (fun hx => hnb hx.2))
        exact ⟨m, b', hb', labOf_pos hm0⟩
  have F0 : (HoonMap.get str.blocks 0).isSome = true := kept_in 0 _ hbs0 (fun hx => hx.1 rfl)
  exact optOK_of_g (chased_loc hC L1) F0 (by rw [hn]; exact chased_inv hC I1) (toStraightF_cnt h)

end Formalization.SkaModel.Total
