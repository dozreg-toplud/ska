import proofs.Total.FinishMid
import proofs.Total.KerfOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+to-straight` of an entry need that is any need: `StraightN`

`straight_optOK` (`PreStraight.lean`) is the step of `+to-straight` behind `+kerf`: the entry need is one
register, so the inputs are a run and the renaming is `renReg sub 1`.  The compile by arguments hands
`+to-straight` any need: when its registers are no run (a baked need, the entry need of `+coerce-soft`) the Hoon
goes the MAP PATH with `+rer` numbering the registers in the order it meets them (`rer` at `run = |`, a state).

* `TrO stf m x`: a step `m` of the map path, read against a FINAL state `stf` of the numbering: the numbering
  stays sane (`WFm`), it only grows (`Below`), and when the state behind the step is below `stf` the step gives
  `x`.  `trO_rer`: `+rer` gives the number that the final state has (`renOf`).  The ops, the jumps and the blocks
  follow (`trO_op`, `trO_fin`, `trO_blob`), and the fold: `mapFold_tr`.
* `toStraightF_specN`: what `+to-straight` of any need returns is the fold of the renaming path at an INJECTIVE
  renaming (behind `unproxy`) that takes the registers of the need below `n-args`.
* `straight_optOK_gen`: `straight_optOK` at any injective renaming.
* `midN_inv`: `MidN` with no ops in front gives the clauses of the blocks entered at the entry block.
* **`straightN : StraightN`**.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-! ## A step of the map path against a final state -/

/-- The numbering is sane: a number is below the counter, and two registers have two numbers. -/
def WFm (st : Nat × TM Nat) : Prop :=
  (∀ x v, HoonMap.get st.2 x = some v → v < st.1) ∧
    ∀ x y v, HoonMap.get st.2 x = some v → HoonMap.get st.2 y = some v → x = y

/-- The numbering `stf` has every number of `st`. -/
def Below (st stf : Nat × TM Nat) : Prop := ∀ x v, HoonMap.get st.2 x = some v → HoonMap.get stf.2 x = some v

theorem Below.refl (st : Nat × TM Nat) : Below st st := fun _ _ h => h

theorem Below.trans {a b c : Nat × TM Nat} (h1 : Below a b) (h2 : Below b c) : Below a c :=
  fun x v h => h2 x v (h1 x v h)

/-- A step of the map path, against the final state `stf`. -/
def TrO {α : Type} (stf : Nat × TM Nat) (m : RM TM α) (x : Option α) : Prop :=
  ∀ st y st', m st = some (y, st') → (WFm st → WFm st') ∧ Below st st' ∧ (Below st' stf → x = some y)

theorem TrO.pure {α : Type} {stf : Nat × TM Nat} (a : α) : TrO stf (Pure.pure a : RM TM α) (some a) := by
  intro st y st' h
  have h' : (some (a, st) : Option (α × (Nat × TM Nat))) = some (y, st') := h
  cases h'
  exact ⟨id, Below.refl _, fun _ => rfl⟩

theorem TrO.bind {α β : Type} {stf : Nat × TM Nat} {m : RM TM α} {f : α → RM TM β} {x : Option α}
    {g : α → Option β} {z : Option β} (hm : TrO stf m x) (hf : ∀ a, TrO stf (f a) (g a)) (e : x.bind g = z) :
    TrO stf (m >>= f) z := by
  intro st y st' h
  have e' : (m >>= f) st = (m st >>= fun p => match p with | (a, s) => f a s) := rfl
  rw [e'] at h
  cases hm' : m st with
  | none => rw [hm'] at h; cases h
  | some p =>
    obtain ⟨a, s1⟩ := p
    rw [hm'] at h
    have h2 : f a s1 = some (y, st') := h
    obtain ⟨w1, b1, v1⟩ := hm st a s1 hm'
    obtain ⟨w2, b2, v2⟩ := hf a s1 y st' h2
    refine ⟨fun w => w2 (w1 w), b1.trans b2, fun hb => ?_⟩
    rw [← e, v1 (b2.trans hb)]
    exact v2 hb

theorem trO_lift {α : Type} {stf : Nat × TM Nat} (x : Option α) : TrO stf (liftR x : RM TM α) x := by
  intro st y st' h
  have h' : (x.map fun a => (a, st)) = some (y, st') := h
  cases x with
  | none => cases h'
  | some a =>
    cases h'
    exact ⟨id, Below.refl _, fun _ => rfl⟩

theorem trO_mapM {α β : Type} {stf : Nat × TM Nat} {f : α → RM TM β} {g : α → β}
    (hf : ∀ a, TrO stf (f a) (some (g a))) : ∀ l : List α, TrO stf (l.mapM f) (some (l.map g))
  | [] => by rw [List.mapM_nil]; exact TrO.pure _
  | a :: r => by
    rw [List.mapM_cons]
    exact TrO.bind (hf a) (fun b => TrO.bind (trO_mapM hf r) (fun bs => TrO.pure (b :: bs)) rfl) rfl

section Rewrite
variable {stf : Nat × TM Nat} {rr : Nat → RM TM Nat} {ρ : Nat → Nat} (hrr : ∀ r, TrO stf (rr r) (some (ρ r)))
include hrr

theorem trO_par (v : List Nat) : TrO stf (rewritePar rr v) (some (v.map ρ)) := trO_mapM hrr v

theorem trO_op (p : Pole) : TrO stf (rewriteOp rr p) (some (renPole ρ p)) := by
  cases p <;> (rw [rewriteOp]; repeat (first
    | exact TrO.pure _
    | apply TrO.bind (hrr _)
    | apply TrO.bind (trO_par hrr _)
    | intro _
    | rfl))

theorem trO_body (bod : List Pole) : TrO stf (rewriteBody rr bod) (some (bod.map (renPole ρ))) :=
  trO_mapM (trO_op hrr) bod

theorem trO_args (j : Jmp) : TrO stf (rewriteArgs rr j) (some (renJmp ρ j)) := by
  unfold rewriteArgs
  split
  · rename_i h
    rcases j with ⟨args, there⟩
    simp only at h
    subst h
    exact TrO.pure _
  · refine TrO.bind (trO_mapM (g := Option.map ρ) (fun a => ?_) _) (fun _ => TrO.pure _) rfl
    cases a with
    | none => exact TrO.pure _
    | some r => exact TrO.bind (hrr r) (fun _ => TrO.pure _) rfl

theorem trO_jump (bs : TM Blob) (j : Jmp) :
    TrO stf (rewriteJump rr bs j) ((chase bs true j).bind fun j' => some (renJmp ρ j')) :=
  TrO.bind (trO_lift _) (fun a => trO_args hrr a) rfl

theorem trO_hop (bs : TM Blob) (j : Jmp) :
    TrO stf (rewriteHop rr bs j) ((chase bs false j).bind fun j' => some (renJmp ρ j')) :=
  TrO.bind (trO_lift _) (fun a => trO_args hrr a) rfl

theorem trO_fin (bs : TM Blob) (fin : Termin) : TrO stf (rewriteFin rr bs fin) (chaseFin bs ρ fin) := by
  cases fin with
  | clq s z o =>
    exact TrO.bind (hrr s) (fun s1 => TrO.bind (trO_jump hrr bs z) (fun z1 =>
      TrO.bind (trO_jump hrr bs o) (fun o1 => TrO.pure (Termin.clq s1 z1 o1)) rfl) rfl)
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | eqq l r z o =>
    exact TrO.bind (hrr l) (fun l1 => TrO.bind (hrr r) (fun r1 => TrO.bind (trO_jump hrr bs z) (fun z1 =>
      TrO.bind (trO_jump hrr bs o) (fun o1 => TrO.pure (Termin.eqq l1 r1 z1 o1)) rfl) rfl) rfl)
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | brn s z o =>
    exact TrO.bind (hrr s) (fun s1 => TrO.bind (trO_jump hrr bs z) (fun z1 =>
      TrO.bind (trO_jump hrr bs o) (fun o1 => TrO.pure (Termin.brn s1 z1 o1)) rfl) rfl)
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | brz s z o =>
    exact TrO.bind (hrr s) (fun s1 => TrO.bind (trO_jump hrr bs z) (fun z1 =>
      TrO.bind (trO_jump hrr bs o) (fun o1 => TrO.pure (Termin.brz s1 z1 o1)) rfl) rfl)
      (by simp only [chaseFin, Option.bind_some]; cases chase bs true z <;> cases chase bs true o <;> rfl)
  | hop t =>
    exact TrO.bind (trO_hop hrr bs t) (fun t1 => TrO.pure (Termin.hop t1))
      (by simp only [chaseFin]; cases chase bs false t <;> rfl)
  | jmp a v => exact TrO.bind (trO_par hrr v) (fun v1 => TrO.pure (Termin.jmp a v1)) rfl
  | jmf a v n => exact TrO.bind (trO_par hrr v) (fun v1 => TrO.pure (Termin.jmf a v1 n)) rfl
  | jsp a s => exact TrO.bind (hrr s) (fun s1 => TrO.pure (Termin.jsp a s1)) rfl
  | jsf a s n => exact TrO.bind (hrr s) (fun s1 => TrO.pure (Termin.jsf a s1 n)) rfl
  | dox v n =>
    refine TrO.bind (trO_par hrr v) (g := fun v1 => if v1 = [] then Option.none else some (Termin.dox v1 n))
      (fun v1 => ?_) (by cases v <;> rfl)
    by_cases h1 : v1 = []
    · rw [if_pos h1, if_pos h1]
      intro st y st' h
      cases h
    · rw [if_neg h1, if_neg h1]
      exact TrO.pure _
  | don s => exact TrO.bind (hrr s) (fun s1 => TrO.pure (Termin.don s1)) rfl
  | bom x =>
    cases x with
    | none => exact TrO.pure _
    | some x =>
      exact TrO.bind (trO_lift (chase bs true ⟨[], x⟩)) (fun j => TrO.pure (Termin.bom (some j.there))) rfl
  | lti n s z o =>
    intro st y st' h
    cases h

theorem trO_blob (bs : TM Blob) (b : Blob) : TrO stf (rewriteBlob rr bs b)
    ((chaseFin bs ρ b.fin).map fun fin => ⟨b.par.map ρ, b.body.map (renPole ρ), fin⟩) :=
  TrO.bind (trO_par hrr b.par) (fun par1 => TrO.bind (trO_body hrr b.body) (fun body1 =>
    TrO.bind (trO_fin hrr bs b.fin) (fun fin1 => TrO.pure (⟨par1, body1, fin1⟩ : Blob)) rfl) rfl)
    (by cases chaseFin bs ρ b.fin <;> rfl)

end Rewrite

/-! ## The fold of the map path is the fold of the renaming path at the final numbering -/

theorem mapFold_tr {rr : Nat → RM TM Nat} {ρ : (Nat × TM Nat) → Nat → Nat}
    (hrr : ∀ stf r, TrO stf (rr r) (some (ρ stf r))) (bs : TM Blob) (stf : Nat × TM Nat) :
    ∀ (l : List Nat) (new : TM Blob) (st : Nat × TM Nat) (newF : TM Blob) (stE : Nat × TM Nat),
      l.foldl (fun acc k => acc.bind fun (x : TM Blob × (Nat × TM Nat)) => (HoonMap.get bs k).bind fun b =>
        if k ≠ 0 ∧ bypassable true b then some (x.1, x.2) else
        (rewriteBlob rr bs b x.2).map fun y => (HoonMap.put x.1 k y.1, y.2)) (some (new, st)) = some (newF, stE) →
      Below stE stf →
      (WFm st → WFm stE) ∧ Below st stE ∧
      l.foldl (fun acc k => acc.bind fun new => (HoonMap.get bs k).bind fun b =>
        (keepBlock bs (ρ stf) k b).map fun kb =>
          match kb with
          | Option.none => new
          | some b1 => HoonMap.put new k b1) (some new) = some newF
  | [], new, st, newF, stE, h, _ => by
    have h' : (some (new, st) : Option (TM Blob × (Nat × TM Nat))) = some (newF, stE) := h
    cases h'
    exact ⟨id, Below.refl _, rfl⟩
  | k :: l, new, st, newF, stE, h, hE => by
    rw [List.foldl_cons] at h
    rw [List.foldl_cons]
    cases hb : HoonMap.get bs k with
    | none =>
      simp only [Option.bind_some, hb, Option.bind_none] at h
      rw [foldl_bind_none'] at h
      cases h
    | some b =>
      simp only [Option.bind_some, hb] at h ⊢
      by_cases hby : k ≠ 0 ∧ bypassable true b = true
      · rw [ite_eq_left hby] at h
        have ek : keepBlock bs (ρ stf) k b = some Option.none := by
          unfold keepBlock
          rw [ite_eq_left hby]
        rw [ek]
        exact mapFold_tr hrr bs stf l new st newF stE h hE
      · rw [ite_eq_right hby] at h
        cases hr : rewriteBlob rr bs b st with
        | none =>
          rw [hr] at h
          simp only [Option.map_none] at h
          rw [foldl_bind_none'] at h
          cases h
        | some p =>
          obtain ⟨b1, st1⟩ := p
          rw [hr] at h
          simp only [Option.map_some] at h
          obtain ⟨w1, bl1, v1⟩ := trO_blob (hrr stf) bs b st b1 st1 hr
          obtain ⟨w2, bl2, hfold⟩ := mapFold_tr hrr bs stf l (HoonMap.put new k b1) st1 newF stE h hE
          refine ⟨fun w => w2 (w1 w), bl1.trans bl2, ?_⟩
          have ek : keepBlock bs (ρ stf) k b = some (some b1) := by
            unfold keepBlock
            rw [ite_eq_right hby]
            have := v1 (bl2.trans hE)
            cases hc : chaseFin bs (ρ stf) b.fin with
            | none => rw [hc] at this; cases this
            | some fin =>
              rw [hc] at this
              simp only [Option.map_some, Option.some.injEq] at this ⊢
              exact this
          rw [ek]
          exact hfold

/-! ## `+rer` -/

/-- The renaming that `+rer` stands for behind `unproxy`: by `ren` on a run, else the number of the final
state `stf`, and past its counter for a register it never met. -/
def baseOf (run : Bool) (ren : Nat → Nat) (stf : Nat × TM Nat) (x : Nat) : Nat :=
  if run then ren x else
  match HoonMap.get stf.2 x with
  | some v => v
  | Option.none => stf.1 + x

/-- The renaming that `+rer` stands for. -/
def renOf (cond : TM (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (stf : Nat × TM Nat) (r : Nat) :
    Nat :=
  baseOf run ren stf (if proxies then unproxy cond r else r)

/-- `+rer` at `run = |` on the register `r'` (behind `unproxy`). -/
theorem trO_rerF (ren : Nat → Nat) (stf : Nat × TM Nat) (r' : Nat) :
    TrO stf (fun st => match HoonMap.get st.2 r' with
      | some r1 => some (r1, st)
      | Option.none => some (st.1, (st.1 + 1, HoonMap.put st.2 r' st.1)) : RM TM Nat)
      (some (baseOf false ren stf r')) := by
  intro st y st' h
  simp only at h
  cases hg : HoonMap.get st.2 r' with
  | some r1 =>
    rw [hg] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨id, Below.refl _, fun hb => ?_⟩
    simp only [baseOf, Bool.false_eq_true, ite_false, hb _ _ hg]
  | none =>
    rw [hg] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun w => ⟨fun x v hx => ?_, fun x z v hx hz => ?_⟩, fun x v hx => ?_, fun hb => ?_⟩
    · have hx' : HoonMap.get (HoonMap.put st.2 r' st.1) x = some v := hx
      rw [HoonMap.get_put] at hx'
      by_cases e : x = r'
      · rw [ite_eq_left e] at hx'; cases hx'; exact Nat.lt_succ_self _
      · rw [ite_eq_right e] at hx'; exact Nat.lt_succ_of_lt (w.1 x v hx')
    · have hx' : HoonMap.get (HoonMap.put st.2 r' st.1) x = some v := hx
      have hz' : HoonMap.get (HoonMap.put st.2 r' st.1) z = some v := hz
      rw [HoonMap.get_put] at hx' hz'
      by_cases e1 : x = r' <;> by_cases e2 : z = r'
      · rw [e1, e2]
      · rw [ite_eq_left e1] at hx'; rw [ite_eq_right e2] at hz'; cases hx'
        exact absurd (w.1 z _ hz') (Nat.lt_irrefl _)
      · rw [ite_eq_right e1] at hx'; rw [ite_eq_left e2] at hz'; cases hz'
        exact absurd (w.1 x _ hx') (Nat.lt_irrefl _)
      · rw [ite_eq_right e1] at hx'; rw [ite_eq_right e2] at hz'
        exact w.2 x z v hx' hz'
    · show HoonMap.get (HoonMap.put st.2 r' st.1) x = some v
      rw [HoonMap.get_put]
      by_cases e : x = r'
      · rw [e, hg] at hx; cases hx
      · rw [ite_eq_right e]; exact hx
    · have : HoonMap.get stf.2 r' = some st.1 :=
        hb _ _ (by show HoonMap.get (HoonMap.put st.2 r' st.1) r' = _; rw [HoonMap.get_put, ite_eq_left rfl])
      simp only [baseOf, Bool.false_eq_true, ite_false, this]

theorem trO_rer (cond : TM (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (stf : Nat × TM Nat)
    (r : Nat) : TrO stf (rer cond proxies run ren r) (some (renOf cond proxies run ren stf r)) := by
  cases run with
  | true =>
    intro st y st' h
    unfold rer at h
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨id, Below.refl _, fun _ => by simp [renOf, baseOf]⟩
  | false =>
    have e : rer cond proxies false ren r = (fun st => match HoonMap.get st.2 (if proxies = true then unproxy cond r else r) with
        | some r1 => some (r1, st)
        | Option.none => some (st.1, (st.1 + 1, HoonMap.put st.2 (if proxies = true then unproxy cond r else r) st.1)) : RM TM Nat) := by
      funext st
      unfold rer
      simp only [Bool.false_eq_true, ite_false]
      cases HoonMap.get st.2 (if proxies = true then unproxy cond r else r) <;> rfl
    rw [e]
    exact trO_rerF ren stf _

/-- What one `+rer` at `run = |` does to the state: the register (behind `unproxy`) has a number, and the counter
moves by one at most. -/
theorem rer_false_step {cond : TM (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat} {r : Nat}
    {st st' : Nat × TM Nat} {y : Nat} (h : rer cond proxies false ren r st = some (y, st')) :
    (HoonMap.get st'.2 (if proxies = true then unproxy cond r else r)).isSome = true ∧ st'.1 ≤ st.1 + 1 := by
  unfold rer at h
  simp only [Bool.false_eq_true, ite_false] at h
  cases hg : HoonMap.get st.2 (if proxies = true then unproxy cond r else r) with
  | some r1 =>
    rw [hg] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by rw [hg]; rfl, Nat.le_succ _⟩
  | none =>
    rw [hg] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by show (HoonMap.get (HoonMap.put st.2 _ st.1) _).isSome = true; rw [HoonMap.get_put, ite_eq_left rfl]; rfl,
      Nat.le_refl _⟩

theorem rm_bind {α β : Type} {m : RM TM α} {f : α → RM TM β} {st st' : Nat × TM Nat} {y : β}
    (h : (m >>= f) st = some (y, st')) : ∃ a s1, m st = some (a, s1) ∧ f a s1 = some (y, st') := by
  have e' : (m >>= f) st = (m st >>= fun p => match p with | (a, s) => f a s) := rfl
  rw [e'] at h
  cases hm' : m st with
  | none => rw [hm'] at h; cases h
  | some p =>
    obtain ⟨a, s1⟩ := p
    rw [hm'] at h
    exact ⟨a, s1, rfl, h⟩

theorem rm_pure {α : Type} {a y : α} {st st' : Nat × TM Nat} (h : (Pure.pure a : RM TM α) st = some (y, st')) :
    y = a ∧ st' = st := by
  have h' : (some (a, st) : Option (α × (Nat × TM Nat))) = some (y, st') := h
  cases h'
  exact ⟨rfl, rfl⟩

theorem below_isSome {st st' : Nat × TM Nat} (h : Below st st') {x : Nat} (hx : (HoonMap.get st.2 x).isSome = true) :
    (HoonMap.get st'.2 x).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
  rw [h x v hv]; rfl

/-- **`+rewrite-input`**, register by register: the count of the arguments is the number of registers of the
need; the numbering stays sane and grows; at `run = |` every register of the need that is no proxy has a number,
and the counter moves by the number of registers at most. -/
theorem rewriteInputGo_spec (cond : TM (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) :
    ∀ (ned : Need) (st : Nat × TM Nat) (input : NeedOrd) (st' : Nat × TM Nat),
      rewriteInputGo (rer cond proxies run ren) ned st = some (input, st') →
      countArgs input = some (flattenNeed ned).length ∧ (WFm st → WFm st') ∧ Below st st' ∧
      (run = false → (∀ r ∈ flattenNeed ned, HoonMap.get cond r = none) →
        (∀ r ∈ flattenNeed ned, (HoonMap.get st'.2 r).isSome = true) ∧ st'.1 ≤ st.1 + (flattenNeed ned).length) := by
  have key : ∀ (r : Nat) (st : Nat × TM Nat) (y : Nat) (st' : Nat × TM Nat),
      rer cond proxies run ren r st = some (y, st') → (WFm st → WFm st') ∧ Below st st' ∧
      (run = false → HoonMap.get cond r = none → (HoonMap.get st'.2 r).isSome = true ∧ st'.1 ≤ st.1 + 1) := by
    intro r st y st' h
    obtain ⟨w, b, -⟩ := trO_rer cond proxies run ren st' r st y st' h
    refine ⟨w, b, fun hrun hc => ?_⟩
    subst hrun
    have := rer_false_step h
    have eu : (if proxies = true then unproxy cond r else r) = r := by
      split
      · simp [unproxy, hc]
      · rfl
    rw [eu] at this
    exact this
  intro ned
  induction ned with
  | none =>
    intro st input st' h
    obtain ⟨rfl, rfl⟩ := rm_pure h
    exact ⟨rfl, id, Below.refl _, fun _ _ => ⟨fun r hr => (by simp [flattenNeed] at hr), Nat.le_refl _⟩⟩
  | lax g r h t _ _ =>
    intro st input st' h
    cases h
  | this r =>
    intro st input st' h
    rw [rewriteInputGo] at h
    obtain ⟨a, s1, h1, h2⟩ := rm_bind h
    obtain ⟨rfl, rfl⟩ := rm_pure h2
    obtain ⟨w, b, k⟩ := key r st a _ h1
    refine ⟨rfl, w, b, fun hrun hc => ?_⟩
    obtain ⟨k1, k2⟩ := k hrun (hc r (by simp [flattenNeed]))
    refine ⟨fun x hx => ?_, by simpa [flattenNeed] using k2⟩
    simp only [flattenNeed, List.mem_singleton] at hx
    subst hx
    exact k1
  | pair p q ihp ihq =>
    intro st input st' h
    rw [rewriteInputGo] at h
    obtain ⟨l, s1, h1, h⟩ := rm_bind h
    obtain ⟨r, s2, h2, h⟩ := rm_bind h
    obtain ⟨rfl, rfl⟩ := rm_pure h
    obtain ⟨c1, w1, b1, k1⟩ := ihp st l s1 h1
    obtain ⟨c2, w2, b2, k2⟩ := ihq s1 r _ h2
    refine ⟨by simp [countArgs, c1, c2, flattenNeed], fun w => w2 (w1 w), b1.trans b2, fun hrun hc => ?_⟩
    obtain ⟨m1, n1⟩ := k1 hrun (fun x hx => hc x (by simp [flattenNeed, hx]))
    obtain ⟨m2, n2⟩ := k2 hrun (fun x hx => hc x (by simp [flattenNeed, hx]))
    refine ⟨fun x hx => ?_, by simp only [flattenNeed, List.length_append]; omega⟩
    simp only [flattenNeed, List.mem_append] at hx
    rcases hx with hx | hx
    · exact below_isSome b2 (m1 x hx)
    · exact m2 x hx
  | both r hd tl ihh iht =>
    intro st input st' h
    rw [rewriteInputGo] at h
    obtain ⟨a, s0, h0, h⟩ := rm_bind h
    obtain ⟨l, s1, h1, h⟩ := rm_bind h
    obtain ⟨t, s2, h2, h⟩ := rm_bind h
    obtain ⟨rfl, rfl⟩ := rm_pure h
    obtain ⟨w0, b0, k0⟩ := key r st a s0 h0
    obtain ⟨c1, w1, b1, k1⟩ := ihh s0 l s1 h1
    obtain ⟨c2, w2, b2, k2⟩ := iht s1 t _ h2
    refine ⟨by simp [countArgs, c1, c2, flattenNeed], fun w => w2 (w1 (w0 w)), (b0.trans b1).trans b2,
      fun hrun hc => ?_⟩
    obtain ⟨m0, n0⟩ := k0 hrun (hc r (by simp [flattenNeed]))
    obtain ⟨m1, n1⟩ := k1 hrun (fun x hx => hc x (by simp [flattenNeed, hx]))
    obtain ⟨m2, n2⟩ := k2 hrun (fun x hx => hc x (by simp [flattenNeed, hx]))
    refine ⟨fun x hx => ?_, by simp only [flattenNeed, List.length_cons, List.length_append]; omega⟩
    simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · subst hx; exact below_isSome (b1.trans b2) m0
    · exact below_isSome b2 (m1 x hx)
    · exact m2 x hx

/-! ## The renamings are injective -/

theorem renReg_injN (r0 n : Nat) : RInj (renReg r0 n) := by
  intro a b h
  unfold renReg at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem baseOf_inj {ren : Nat → Nat} {stf : Nat × TM Nat} (hw : WFm stf) : RInj (baseOf false ren stf) := by
  intro a b h
  simp only [baseOf, Bool.false_eq_true, ite_false] at h
  cases ha : HoonMap.get stf.2 a with
  | some va =>
    cases hb : HoonMap.get stf.2 b with
    | some vb =>
      rw [ha, hb] at h
      simp only at h
      subst h
      exact hw.2 a b va ha hb
    | none =>
      rw [ha, hb] at h
      simp only at h
      have := hw.1 a va ha
      omega
  | none =>
    cases hb : HoonMap.get stf.2 b with
    | some vb =>
      rw [ha, hb] at h
      simp only at h
      have := hw.1 b vb hb
      omega
    | none =>
      rw [ha, hb] at h
      simp only at h
      omega

theorem isRun_mem : ∀ (l : List Nat) (r0 i : Nat), isRun l r0 i = true → ∀ r ∈ l, r0 + i ≤ r ∧ r < r0 + i + l.length
  | [], _, _, _, r, hr => by cases hr
  | a :: l, r0, i, h, r, hr => by
    simp only [isRun, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hr with e | hr'
    · subst e
      simp only [List.length_cons]
      omega
    · have := isRun_mem l r0 (i + 1) h.2 r hr'
      simp only [List.length_cons]
      omega

/-! ## What `+to-straight` of any need returns -/

/-- **`+to-straight` of any need whose registers are no proxies**: the fold of the renaming path at an injective
renaming behind `unproxy`, which takes the registers of the need below `n-args`, on the blocks with the block `o`
moved to 0. -/
theorem toStraightF_specN {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = none)
    (h : toStraightF cond blocks ned o = some str) :
    ∃ start ρ, HoonMap.get blocks o = some start ∧ RInj ρ ∧ (∀ r ∈ flattenNeed ned, ρ r < str.nargs) ∧
      renameBlocks (HoonMap.put (HoonMap.del blocks o) 0 start) (fun r => ρ (unproxy cond r)) = some str.blocks := by
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    refine ⟨start, ?_⟩
    simp only [hs, Option.bind_some] at h
    obtain ⟨⟨input, st1⟩, hin, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨nargs, hcnt, h⟩ := Option.bind_eq_some_iff.mp h
    unfold rewriteInput at hin
    rw [ite_eq_left rfl] at hin
    obtain ⟨c1, w1, b1, k1⟩ := rewriteInputGo_spec cond (hasProxies cond) _ _ ned _ input st1 hin
    rw [c1] at hcnt
    cases hcnt
    have w0 : WFm ((0, HoonMap.empty) : Nat × TM Nat) :=
      ⟨fun x v hx => (by rw [HoonMap.get_empty] at hx; cases hx), fun x y v hx _ => (by rw [HoonMap.get_empty] at hx; cases hx)⟩
    have wst1 := w1 w0
    cases hrun : isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0 with
    | true =>
      rw [hrun] at h hin
      refine ⟨renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length, rfl, renReg_injN _ _, fun r hr => ?_, ?_⟩
      · have := isRun_mem _ _ _ hrun r hr
        have e : str.nargs = (flattenNeed ned).length := by
          split at h
          · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
          · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
        rw [e]
        unfold renReg
        split
        · omega
        · split <;> omega
      · cases hp : hasProxies cond with
        | false =>
          rw [hp] at h
          simp only [Bool.not_false, Bool.and_self, ite_true] at h
          obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
          have e : (fun r => renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length (unproxy cond r)) =
              renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length := by
            funext r; rw [unproxy_id hp]
          rw [e]; exact hnew
        | true =>
          rw [hp] at h
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h
          obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [mapBlocks_eq (ρ := fun r => renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length (unproxy cond r))
            (fun r => by
              have := isP_rer cond true (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length) r
              simpa using this)] at hnew
          exact hnew
    | false =>
      rw [hrun] at h hin k1
      simp only [Bool.false_and, Bool.false_eq_true, ite_false] at h
      obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
      unfold mapBlocks at hnew
      obtain ⟨⟨newF, stE⟩, hfold, e⟩ := Option.map_eq_some_iff.mp hnew
      simp only at e
      subst e
      obtain ⟨wE, bE, hren⟩ := mapFold_tr (ρ := renOf cond (hasProxies cond) false
          (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length))
        (fun stf r => trO_rer cond (hasProxies cond) false _ stf r) _ stE _ _ st1 newF stE hfold (Below.refl _)
      obtain ⟨m1, n1⟩ := k1 rfl hc
      refine ⟨baseOf false (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length) stE, rfl,
        baseOf_inj (wE wst1), fun r hr => ?_, ?_⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (m1 r hr)
        have hlt := wst1.1 r v hv
        simp only [baseOf, Bool.false_eq_true, ite_false, bE r v hv]
        show v < (flattenNeed ned).length
        omega
      · have e : (fun r => baseOf false (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length) stE
            (unproxy cond r)) = renOf cond (hasProxies cond) false
              (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length) stE := by
          funext r
          unfold renOf
          cases hp : hasProxies cond with
          | false => simp only [Bool.false_eq_true, ite_false]; rw [unproxy_id hp]
          | true => simp only [ite_true]
        rw [e]
        exact hren

/-! ## `straight_optOK` at any injective renaming -/

/-- **`OptPre` of a straight that is the fold of the renaming path** at an injective renaming behind `unproxy`,
from the clauses of the blocks entered at `o` with the registers `In` given, which the renaming takes below
`n-args`.  The text is the one of `straight_optOK` (`PreStraight.lean`), with the renaming a parameter. -/
theorem straight_optOK_gen {g : Comp.Gen TM} {o : Nat} {str : Straight TM} (hpre : StraightPre g o)
    {ρ : Nat → Nat} (hinj : RInj ρ) {In : Nat → Prop} (loc : GLoc (unpG g)) (inv : GInv In (unpG g) o)
    (hin : ∀ r, In r → ρ r < str.nargs) {start : Blob} (hs : HoonMap.get g.blocks o = some start)
    (hren : renameBlocks (HoonMap.put (HoonMap.del g.blocks o) 0 start) (fun r => ρ (unproxy g.cond r)) =
      some str.blocks) (hcnt : Comp.countArgs str.need = some str.nargs) : OptPre str := by
  have hbs := strBs_of hs
  have ho0 : o ≠ 0 := fun e => by rw [e, hpre.zero] at hs; cases hs
  have hbs0 : HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) 0 = some start := by
    rw [HoonMap.get_put, ite_eq_left rfl]
  have hbso : HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) o = none := by
    rw [HoonMap.get_put, ite_eq_right ho0, HoonMap.get_del, ite_eq_left rfl]
  obtain ⟨rank, hr⟩ := hpre.chase.acyc
  -- the blocks renamed, before the chase
  have eK : mapG (renBlob fun r => ρ (unproxy g.cond r)) (HoonMap.get g.blocks) =
      mapG (renBlob ρ) (unpG g) := by
    funext k
    show (HoonMap.get g.blocks k).map _ = ((HoonMap.get g.blocks k).map _).map _
    cases HoonMap.get g.blocks k with
    | none => rfl
    | some b => simp only [Option.map_some]; rw [renBlob_comp']
  have I1 : GInv (· < str.nargs) (mapG (renBlob fun r => ρ (unproxy g.cond r)) (HoonMap.get g.blocks)) o := by
    rw [eK]
    refine (gInv_ren hinj inv).mono fun r' hr' => ?_
    obtain ⟨r, e, e'⟩ := hr'
    subst e'
    exact hin r e
  have L1 : GLoc (mapG (renBlob fun r => ρ (unproxy g.cond r)) (HoonMap.get g.blocks)) := by
    rw [eK]; exact gLoc_ren hinj loc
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
  have hC : Chased (mapG (renBlob fun r => ρ (unproxy g.cond r)) (HoonMap.get g.blocks))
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
        refine ⟨hko, renBlob (fun r => ρ (unproxy g.cond r)) b, ?_, rfl, rfl, ?_, ?_, s3, s4⟩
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
          refine ⟨renJmp (fun r => ρ (unproxy g.cond r)) j, ?_, ?_, h0, ?_⟩
          · show _ ∈ getJmps (renFin _ b.fin)
            rw [getJmps_ren]
            exact List.mem_map_of_mem hj
          · show Chain _ (twoWay (renFin _ b.fin)) _ _
            rw [twoWay_ren]
            exact chain_map _ hch
          · refine kept_in jc.there bc ?_ (fun hx => by rw [hx.2] at hkept; cases hkept)
            rw [hbs.1 _ h0 hno]; exact hbc
    · have hm' : (HoonMap.get g.blocks m).map (renBlob fun r => ρ (unproxy g.cond r)) = some b1 := hm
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
  exact optOK_of_g (chased_loc hC L1) F0 (chased_inv hC I1) hcnt


/-! ## From `MidN` to the clauses of the blocks -/

theorem unp_none {c : TM (Nat × List Nat)} {x : Nat} (h : HoonMap.get c x = none) : unproxy c x = x := by
  simp [unproxy, h]

theorem renFin_noltiN {u : Nat → Nat} {f : Termin} (h : ∀ n s z o, f ≠ Termin.lti n s z o) :
    ∀ n s z o, renFin u f ≠ Termin.lti n s z o := by
  intro n s z o e
  cases f with
  | lti n' s' z' o' => exact h _ _ _ _ rfl
  | _ => simp [renFin] at e

/-- The clauses of the blocks that are no path clauses, from `MidN` and the statics of `+to-straight`. -/
theorem gLoc_unp {g : Comp.Gen TM} {o : Nat} (hpre : StraightPre g o) {giv : List Nat} {pre : Nat → List Pole}
    (hM : MidN g o giv pre) : GLoc (unpG g) := by
  have hu : ∀ k b, HoonMap.get g.blocks k = some b → b.par.map (unproxy g.cond) = b.par := by
    intro k b hb
    have : b.par.map (unproxy g.cond) = b.par.map id :=
      List.map_congr_left fun x hx => unp_none (hM.proxy.1 k b hb x (List.mem_append_left _ hx))
    rw [this, List.map_id]
  have jm : ∀ {b : Blob} {j' : Jmp}, j' ∈ getJmps (renBlob (unproxy g.cond) b).fin →
      ∃ j ∈ getJmps b.fin, j' = renJmp (unproxy g.cond) j := by
    intro b j' hj'
    have hj'' : j' ∈ getJmps (renFin (unproxy g.cond) b.fin) := hj'
    rw [getJmps_ren] at hj''
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj''
    exact ⟨j, hj, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k b' hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    show (b.par.map (unproxy g.cond)).Nodup
    rw [hu k b hb]; exact hM.par k b hb
  · intro k b' j' hb' h2 hj'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    have h2' : twoWay (renFin (unproxy g.cond) b.fin) = true := h2
    rw [twoWay_ren] at h2'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    show j.args.map (Option.map (unproxy g.cond)) = []
    rw [hM.two k b j hb h2' hj]; rfl
  · intro k b' j' b2' hb' hj' hb2'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    obtain ⟨b2, hb2, rfl⟩ := Option.map_eq_some_iff.mp hb2'
    show (j.args.map (Option.map (unproxy g.cond))).length = (b2.par.map (unproxy g.cond)).length
    rw [List.length_map, List.length_map]
    exact hM.arity k b j b2 hb hj hb2
  · intro k b' hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact renFin_noltiN (hpre.nolti k b hb)
  · intro k b' j' hb' hj'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    show ((HoonMap.get g.blocks j.there).map (renBlob (unproxy g.cond))).isSome = true
    rw [Option.isSome_map]
    exact hpre.chase.tgt k b hb j.there (getJmps_targets hj)
  · obtain ⟨rank, hr⟩ := hpre.chase.acyc
    refine ⟨rank, fun k b' j' hb' hj' => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    exact hr k b hb j.there (getJmps_targets hj)

/-- **The path clauses of the blocks entered at the entry block with the given registers given**, from `MidN`
with no ops in front (its view has a block 0 that fills them). -/
theorem midN_inv {g : Comp.Gen TM} {o : Nat} {giv : List Nat} (hz : HoonMap.get g.blocks 0 = none)
    (hM : MidN g o giv (fun _ => [])) : GInv (· ∈ giv) (unpG g) o := by
  have hv : ∀ k b, unpG g k = some b → midView g o giv (fun _ => []) k = some b := by
    intro k b hb
    have k0 : k ≠ 0 := fun e => by
      rw [e] at hb
      have hb' : (HoonMap.get g.blocks 0).map (renBlob (unproxy g.cond)) = some b := hb
      rw [hz] at hb'; cases hb'
    unfold midView
    rw [ite_eq_right k0]
    simp only [List.append_nil]
    exact hb
  have hv0 : midView g o giv (fun _ => []) 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩ := by
    unfold midView
    rw [ite_eq_left rfl]
  have hvk : ∀ k b, k ≠ 0 → midView g o giv (fun _ => []) k = some b → unpG g k = some b := by
    intro k b k0 h
    unfold midView at h
    rw [ite_eq_right k0] at h
    simp only [List.append_nil] at h
    exact h
  have hj0 : (⟨[], o⟩ : Jmp) ∈ getJmps (Termin.hop ⟨[], o⟩) := List.mem_singleton.mpr rfl
  have gf : ∀ {x z : Nat}, GFrom (unpG g) x z → GFrom (midView g o giv (fun _ => [])) x z := by
    intro x z h
    induction h with
    | refl x => exact GFrom.refl x
    | step hb hj _ ih => exact GFrom.step (hv _ _ hb) hj ih
  have g0 : ∀ {z : Nat}, GFrom (unpG g) o z → GFrom (midView g o giv (fun _ => [])) 0 z :=
    fun h => GFrom.step hv0 hj0 (gf h)
  have gp : ∀ {l : List Nat}, GPath (unpG g) o l → GPath (midView g o giv (fun _ => [])) 0 (l ++ [0]) := by
    intro l h
    induction h with
    | start => exact GPath.step GPath.start hv0 hj0
    | step _ hb hj ih => exact GPath.step ih (hv _ _ hb) hj
  have gd : ∀ r, GDefd (unpG g) r → GDefd (midView g o giv (fun _ => [])) r :=
    fun r ⟨k, b, hb, hr⟩ => ⟨k, b, hv k b hb, hr⟩
  have hng : ∀ r ∈ giv, ¬ GDefd (unpG g) r := by
    intro r hr ⟨k, b', hb', hd⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    rw [blockDefs_ren] at hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    rw [unp_none (hM.proxy.1 k b hb x hx)] at hr
    exact hM.given.2.2 x hr k b hb hx
  have fd : blockDefs ⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩ = giv := by
    show [] ++ (fillOps giv).filterMap aliasDst = giv
    rw [List.nil_append]
    exact dsts_imms giv
  have site : ∀ r s, GDefSite (unpG g) r s → GDefSite (midView g o giv (fun _ => [])) r s := by
    intro r s d
    obtain ⟨k, oi⟩ := s
    cases oi with
    | none =>
      obtain ⟨b, hb, hr⟩ := d
      exact ⟨b, hv k b hb, hr⟩
    | some i =>
      obtain ⟨b, op, hb, h1, h2⟩ := d
      exact ⟨b, op, hv k b hb, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y b j hb hj r hr z bz hz' hbz
    exact hM.view.down y b j (hv y b hb) hj r hr z bz (gf hz') (hv z bz hbz)
  · intro x p b hp hb i r hread hdef
    have hp' : GPath (midView g o giv (fun _ => [])) 0 (x :: (p ++ [0])) := by
      have := gp hp
      rwa [List.cons_append] at this
    rcases hM.view.first x (p ++ [0]) b hp' (hv x b hb) i r hread (gd r hdef) with h | h | ⟨o', ho', b', hb', hr'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases e0 : o' = 0
      · subst e0
        rw [hv0] at hb'
        cases hb'
        rw [fd] at hr'
        exact absurd hdef (hng r hr')
      · refine Or.inr (Or.inr ⟨o', ?_, b', hvk o' b' e0 hb', hr'⟩)
        rcases List.mem_append.mp ho' with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) e0
  · intro r s s' h1 d1 h2 d2
    exact hM.view.once r s s' (g0 h1) (site r s d1) (g0 h2) (site r s' d2)
  · intro x b i r hx hb hread
    rcases hM.view.reads x b i r (g0 hx) (hv x b hb) hread with ⟨k, b', hb', hr'⟩ | h
    · by_cases k0 : k = 0
      · subst k0
        rw [hv0] at hb'
        cases hb'
        rw [fd] at hr'
        exact Or.inr hr'
      · exact Or.inl ⟨k, b', hvk k b' k0 hb', hr'⟩
    · exact absurd h id

/-- **`+to-straight` of any entry need gives `OptPre`** from `MidN` of the state it is called on and the statics. -/
theorem straightN : StraightN := by
  intro g o ned str hpre hM h
  obtain ⟨start, ρ, hs, hinj, hlt, hren⟩ := toStraightF_specN (fun r hr => (hM.given.2.1 r hr).1) h
  exact straight_optOK_gen hpre hinj (gLoc_unp hpre hM) (midN_inv hpre.zero hM) hlt hs hren (toStraightF_cnt h)

end Formalization.SkaModel.Total
