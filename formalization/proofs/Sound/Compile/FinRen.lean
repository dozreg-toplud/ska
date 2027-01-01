import proofs.Sound.Compile.FinSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Runs under a renaming of registers

`+to-straight` renames every register of the blocks (`renReg` on the renaming path, the map of `+rer` on the map
path).  A renaming that is injective does not change what a run does:

1. `RenRel`, `Inj`, `evalPass_ren`, `localPole_ren`, `execPole_ren`: one op under a renaming.
2. `runOps_ren`, `finStep_ren`, `blockStep_ren`, `runFrom_ren`: a body, a terminator, a block, a run. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## Registers under a renaming -/

/-- `R'` holds at `ren r` what `R` holds at `r`: the same value, the same
poison, or nothing. -/
def RenRel (ren : Nat → Nat) (R R' : Map (Option Noun)) : Prop :=
  ∀ r, HoonMap.get R' (ren r) = HoonMap.get R r

def Inj (ren : Nat → Nat) : Prop := ∀ a b, ren a = ren b → a = b

section Ren
variable {ren : Nat → Nat}

theorem RenRel.rd {R R' : Map (Option Noun)} (h : RenRel ren R R') (r : Nat) :
    SkaModel.read (ren r) R' = SkaModel.read r R := by
  unfold SkaModel.read; rw [h r]

theorem RenRel.put (hi : Inj ren) {R R' : Map (Option Noun)} (h : RenRel ren R R') (d : Nat)
    (u : Option Noun) : RenRel ren (HoonMap.put R d u) (HoonMap.put R' (ren d) u) := by
  intro r
  simp only [HoonMap.get_put]
  by_cases e : r = d
  · subst e; simp
  · rw [ite_eq_right (fun h' => e (hi _ _ h')), ite_eq_right e]; exact h r

theorem RenRel.store (hi : Inj ren) {R R' : Map (Option Noun)} (h : RenRel ren R R') (d : Nat) (v : Noun) :
    RenRel ren (store d v R) (store (ren d) v R') := h.put hi d (some v)

theorem RenRel.poison (hi : Inj ren) {R R' : Map (Option Noun)} (h : RenRel ren R R') (p : Nat) :
    RenRel ren (poison p R) (poison (ren p) R') := h.put hi p none

theorem RenRel.mapM {R R' : Map (Option Noun)} (h : RenRel ren R R') : ∀ (v : List Nat),
    (v.map ren).mapM (SkaModel.read · R') = v.mapM (SkaModel.read · R)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.mapM_cons, h.rd x, RenRel.mapM h xs]

/-- Related optional register maps. -/
def RenO (ren : Nat → Nat) : Option (Map (Option Noun)) → Option (Map (Option Noun)) → Prop
  | Option.none, Option.none => True
  | some a, some b => RenRel ren a b
  | _, _ => False

theorem evalPassLoop_ren (hi : Inj ren) : ∀ (args : List (Option Nat)) (par : List Nat) {R R' : Map (Option Noun)},
    RenRel ren R R' →
    RenO ren (evalPassLoop args par R) (evalPassLoop (args.map (Option.map ren)) (par.map ren) R')
  | [], par, R, R', h => by cases par <;> simp [evalPassLoop, RenO, h]
  | a :: args, [], _, _, h => by simp [evalPassLoop, RenO]
  | a :: args, p :: par, R, R', h => by
      cases a with
      | none =>
        simp only [evalPassLoop, List.map_cons, Option.map_none, Option.bind_some]
        exact evalPassLoop_ren hi args par (h.poison hi p)
      | some r =>
        simp only [evalPassLoop, List.map_cons, Option.map_some, move]
        rw [h r]
        cases e : HoonMap.get R r with
        | none => simp [RenO]
        | some u => simpa using evalPassLoop_ren hi args par (h.put hi p u)

theorem evalPass_ren (hi : Inj ren) (args : List (Option Nat)) (par : List Nat) {R R' : Map (Option Noun)}
    (h : RenRel ren R R') :
    RenO ren (evalPass args par R) (evalPass (args.map (Option.map ren)) (par.map ren) R') := by
  unfold evalPass
  split <;> split
  · exact evalPassLoop_ren hi args par h
  · rename_i h1 h2; exfalso; apply h2; rw [List.all_eq_true] at h1 ⊢
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; have := h1 a ha
    cases a with
    | none => rfl
    | some r =>
      have h' : ¬ r ∈ par := by simpa using this
      simpa using (fun x hx e => h' (hi _ _ e ▸ hx) : ∀ x, x ∈ par → ¬ren x = ren r)
  · rename_i h1 h2; exfalso; apply h1; rw [List.all_eq_true] at h2 ⊢
    intro a ha; have := h2 _ (List.mem_map_of_mem ha)
    cases a with
    | none => rfl
    | some r =>
      have h' : ∀ x, x ∈ par → ¬ren x = ren r := by simpa using this
      simpa using (fun hr => h' r hr rfl : ¬ r ∈ par)
  · trivial

/-! ## Ops under a renaming -/

/-- Related results of an op. -/
def RenP (ren : Nat → Nat) {σ : Type} : Option (Tone × Map (Option Noun) × Trace × σ) →
    Option (Tone × Map (Option Noun) × Trace × σ) → Prop
  | Option.none, Option.none => True
  | some (a, R, t, s), some (a', R', t', s') => a = a' ∧ t = t' ∧ s = s' ∧ RenRel ren R R'
  | _, _ => False

/-- Related results of a local op. -/
def RenL (ren : Nat → Nat) : Option (Tone × Map (Option Noun) × Trace) → Option (Tone × Map (Option Noun) × Trace) → Prop
  | Option.none, Option.none => True
  | some (a, R, t), some (a', R', t') => a = a' ∧ t = t' ∧ RenRel ren R R'
  | _, _ => False

theorem localPole_ren (hi : Inj ren) (lib : Lib) (gul : Noun) (p : Pole) {R R' : Map (Option Noun)} (t : Trace)
    (h : RenRel ren R R') : RenL ren (localPole lib gul p R t) (localPole lib gul (renPole ren p) R' t) := by
  cases p with
  | imm n d => simpa [localPole, renPole, RenL] using h.store hi d n
  | mov s d =>
    simp only [localPole, renPole, move, h s]
    cases HoonMap.get R s <;> simp [RenL, h.put hi]
  | inc s d =>
    simp only [localPole, renPole, h.rd s]
    cases e : SkaModel.read s R with
    | none => simp [RenL]
    | some v => cases v <;> simp [RenL, h, h.store hi]
  | con a b d =>
    simp only [localPole, renPole, h.rd a, h.rd b]
    cases SkaModel.read a R <;> cases SkaModel.read b R <;> simp [RenL, h.store hi]
  | hed s d =>
    simp only [localPole, renPole, h.rd s]
    cases e : SkaModel.read s R with
    | none => simp [RenL]
    | some v => cases v <;> simp [RenL, h.store hi]
  | tal s d =>
    simp only [localPole, renPole, h.rd s]
    cases e : SkaModel.read s R with
    | none => simp [RenL]
    | some v => cases v <;> simp [RenL, h.store hi]
  | cel q =>
    simp only [localPole, renPole, h.rd q]
    cases e : SkaModel.read q R with
    | none => simp [RenL]
    | some v => cases v <;> simp [RenL, h]
  | lob q =>
    simp only [localPole, renPole, h.rd q]
    cases e : SkaModel.read q R with
    | none => simp [RenL]
    | some v => by_cases hv : v = A 0 ∨ v = A 1 <;> simp [RenL, h, hv]
  | equ a b =>
    simp only [localPole, renPole, h.rd a, h.rd b]
    cases SkaModel.read a R <;> cases SkaModel.read b R <;> simp [RenL, h]
  | hsp n f => simp [localPole, renPole, RenL, h]
  | hse n f => simp [localPole, renPole, RenL, h]
  | hdp n q f => simp [localPole, renPole, RenL, h]
  | hde n q f => simp [localPole, renPole, RenL, h]
  | htp n q f =>
    simp only [localPole, renPole, h.rd q]
    cases SkaModel.read q R <;> simp [RenL, h]
  | hmp a v f =>
    simp only [localPole, renPole, h.mapM v]
    cases v.mapM (SkaModel.read · R) <;> simp [RenL, h]
  | hcp n f => simp [localPole, renPole, RenL, h]
  | hte =>
    simp only [localPole, renPole]
    cases popTrace t <;> simp [RenL, h]
  | spy e q d =>
    simp only [localPole, renPole, h.rd e, h.rd q]
    split
    · simp [RenL, h]
    · cases SkaModel.read e R <;> cases SkaModel.read q R <;> simp only [Option.bind_none, Option.bind_some, RenL]
      rename_i ref pax
      cases lib.slam gul (C ref pax) <;> simp only [Option.bind_none, Option.bind_some, RenL]
      rename_i res
      cases scryDecode res <;> simp only [Option.bind_none, Option.bind_some, RenL]
      rename_i dr
      cases dr <;> simp [RenL, h, h.store hi]
  | nok u f d => simp [localPole, renPole, RenL]
  | cal a v d => simp [localPole, renPole, RenL]
  | caf a v d n => simp [localPole, renPole, RenL]
  | cam a v d k => simp [localPole, renPole, RenL]
  | csl a s d => simp [localPole, renPole, RenL]
  | csf a s d n => simp [localPole, renPole, RenL]
  | csm a s d k => simp [localPole, renPole, RenL]
  | rtl i d => simp [localPole, renPole, RenL]

theorem afterCall_ren (hi : Inj ren) {σ : Type} (st : σ) {R R' : Map (Option Noun)} (t : Trace) (d : Nat)
    (h : RenRel ren R R') (ton : Tone) : RenP ren (afterCall st R t d ton) (afterCall st R' t (ren d) ton) := by
  cases ton <;> simp [afterCall, RenP, h, h.store hi]

theorem execPole_local (lib : Lib) {σ : Type} (O : Oracle σ) (gul : Noun) (st : σ) (q : Pole)
    (R : Map (Option Noun)) (t : Trace)
    (h1 : ∀ u f d, q ≠ Pole.nok u f d) (h2 : ∀ a v d, q ≠ Pole.cal a v d) (h3 : ∀ a v d n, q ≠ Pole.caf a v d n)
    (h4 : ∀ a v d k, q ≠ Pole.cam a v d k) (h5 : ∀ a s d, q ≠ Pole.csl a s d)
    (h6 : ∀ a s d n, q ≠ Pole.csf a s d n) (h7 : ∀ a s d k, q ≠ Pole.csm a s d k) :
    execPole lib O gul st q R t = (localPole lib gul q R t).map fun (ton, regs', trace') => (ton, regs', trace', st) := by
  cases q with
  | nok u f d => exact absurd rfl (h1 u f d)
  | cal a v d => exact absurd rfl (h2 a v d)
  | caf a v d n => exact absurd rfl (h3 a v d n)
  | cam a v d k => exact absurd rfl (h4 a v d k)
  | csl a s d => exact absurd rfl (h5 a s d)
  | csf a s d n => exact absurd rfl (h6 a s d n)
  | csm a s d k => exact absurd rfl (h7 a s d k)
  | _ => rfl

theorem execPole_ren (hi : Inj ren) (lib : Lib) {σ : Type} (O : Oracle σ) (gul : Noun) (st : σ) (p : Pole)
    {R R' : Map (Option Noun)} (t : Trace) (h : RenRel ren R R') :
    RenP ren (execPole lib O gul st p R t) (execPole lib O gul st (renPole ren p) R' t) := by
  have hloc : ∀ q : Pole,
      RenP ren ((localPole lib gul q R t).map fun (ton, regs', trace') => (ton, regs', trace', st))
        ((localPole lib gul (renPole ren q) R' t).map fun (ton, regs', trace') => (ton, regs', trace', st)) := by
    intro q
    have := localPole_ren hi lib gul q t h
    revert this
    cases localPole lib gul q R t <;> cases localPole lib gul (renPole ren q) R' t <;> simp [RenL, RenP]
  cases p with
  | nok u f d =>
    simp only [execPole, renPole, h.rd u, h.rd f]
    cases SkaModel.read u R <;> cases SkaModel.read f R <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vu vf
    cases O.nok st vu vf gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i r; obtain ⟨ton, st'⟩ := r
    cases ton <;> simp [RenP, h, h.store hi]
  | cal a v d =>
    simp only [execPole, renPole, h.mapM v]
    cases v.mapM (SkaModel.read · R) <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vs
    cases O.call st a false vs t gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    exact afterCall_ren hi _ t d h _
  | caf a v d n =>
    simp only [execPole, renPole, h.mapM v]
    cases v.mapM (SkaModel.read · R) <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vs
    cases O.call st a false vs t gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    exact afterCall_ren hi _ t d h _
  | cam a v d k =>
    simp only [execPole, renPole, h.mapM v]
    cases v.mapM (SkaModel.read · R) <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vs
    cases O.call st a false vs t gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    exact afterCall_ren hi _ t d h _
  | csl a s d =>
    simp only [execPole, renPole, h.rd s]
    cases SkaModel.read s R <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vs
    cases O.call st a true [vs] t gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    exact afterCall_ren hi _ t d h _
  | csf a s d n =>
    simp only [execPole, renPole, h.rd s]
    cases SkaModel.read s R <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vs
    cases O.call st a true [vs] t gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    exact afterCall_ren hi _ t d h _
  | csm a s d k =>
    simp only [execPole, renPole, h.rd s]
    cases SkaModel.read s R <;> simp only [Option.bind_none, Option.bind_some, RenP]
    rename_i vs
    cases O.call st a true [vs] t gul <;> simp only [Option.bind_none, Option.bind_some, RenP]
    exact afterCall_ren hi _ t d h _
  | _ =>
    rw [execPole_local, execPole_local]
    · exact hloc _
    all_goals (intros; simp [renPole])

/-! ## The parts of a product behind a call, under a renaming -/

/-- Related results of what `+eval-blob` takes behind an op: the renamed ops are left, on related stores. -/
def RenT (ren : Nat → Nat) : Option (Map (Option Noun) × List Pole) → Option (Map (Option Noun) × List Pole) → Prop
  | Option.none, Option.none => True
  | some (R, K), some (R', K') => K' = K.map (renPole ren) ∧ RenRel ren R R'
  | _, _ => False

theorem rtlLoop_ren (hi : Inj ren) (parts : List Noun) : ∀ (bod : List Pole) (R R' : Map (Option Noun)),
    RenRel ren R R' → RenT ren (rtlLoop parts R bod) (rtlLoop parts R' (bod.map (renPole ren)))
  | [], R, R', h => by
    rw [List.map_nil, rtlLoop_nil, rtlLoop_nil]; exact ⟨rfl, h⟩
  | p :: bod, R, R', h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      show RenT ren (rtlLoop parts R (Pole.rtl i d :: bod))
        (rtlLoop parts R' (Pole.rtl i (ren d) :: bod.map (renPole ren)))
      rw [rtlLoop_rtl, rtlLoop_rtl]
      cases parts[i]? with
      | none => trivial
      | some v => exact rtlLoop_ren hi parts bod _ _ (h.store hi d v)
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      have h2 : rtlHead ((p :: bod).map (renPole ren)) = false := by
        cases p <;> first | rfl | exact absurd rfl hp
      rw [rtlLoop_stop parts R h1, rtlLoop_stop parts R' h2]
      exact ⟨rfl, h⟩

/-- **What `+eval-blob` takes behind an op, under a renaming**: the register of the call and the registers of the
`%rtl` ops are renamed with the rest. -/
theorem takeParts_ren (hi : Inj ren) (Rs : Bell → Option Rets) (p : Pole) (bod : List Pole)
    {R R' : Map (Option Noun)} (h : RenRel ren R R') :
    RenT ren (takeParts Rs p R bod) (takeParts Rs (renPole ren p) R' (bod.map (renPole ren))) := by
  have hc : ∀ (sap : Rets) (d : Nat),
      RenT ren (takeCall sap d R bod) (takeCall sap (ren d) R' (bod.map (renPole ren))) := by
    intro sap d
    cases sap with
    | one => exact ⟨rfl, h⟩
    | pair a b =>
      simp only [takeCall, h.rd d]
      cases SkaModel.read d R with
      | none => trivial
      | some w =>
        simp only [Option.bind_some]
        cases (Rets.pair a b).parts w with
        | none => trivial
        | some parts =>
          simp only [Option.bind_some]
          cases parts[0]? with
          | none => trivial
          | some v => exact rtlLoop_ren hi parts bod _ _ (h.store hi d v)
  cases p with
  | cal a v d => exact hc _ d
  | caf a v d n => exact hc _ d
  | _ => exact ⟨rfl, h⟩

end Ren

end Comp
end SkaModel
end Formalization

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type} {ren : Nat → Nat}

theorem runOps_ren_le (hi : Inj ren) (O : Oracle σ) (scry : Noun) :
    ∀ (n : Nat) (ops : List Pole), ops.length ≤ n → ∀ (st : σ) (R R' : Regs) (tr : Trace), RenRel ren R R' →
      RenP ren (runOps O scry st R tr ops) (runOps O scry st R' tr (ops.map (renPole ren)))
  | _, [], _, st, R, R', tr, h => by
    rw [List.map_nil, runOps_nil, runOps_nil]; exact ⟨rfl, rfl, rfl, h⟩
  | 0, p :: rest, hn, _, _, _, _, _ => absurd hn (by simp)
  | n + 1, p :: rest, hn, st, R, R', tr, h => by
    rw [List.map_cons, runOps_cons, runOps_cons]
    have hp := execPole_ren hi libT O scry st p tr h
    cases e1 : execPole libT O scry st p R tr with
    | none =>
      cases e2 : execPole libT O scry st (renPole ren p) R' tr with
      | none => trivial
      | some y => rw [e1, e2] at hp; exact hp.elim
    | some x =>
      cases e2 : execPole libT O scry st (renPole ren p) R' tr with
      | none => rw [e1, e2] at hp; exact hp.elim
      | some y =>
        rw [e1, e2] at hp
        obtain ⟨t, a, tr1, st1⟩ := x
        obtain ⟨t', a', tr1', st1'⟩ := y
        obtain ⟨rfl, rfl, rfl, hA⟩ := hp
        simp only [Option.bind_some]
        cases t with
        | zero v =>
          simp only
          have ht := takeParts_ren hi (O.rets st1) p rest hA
          cases e3 : takeParts (O.rets st1) p a rest with
          | none =>
            cases e4 : takeParts (O.rets st1) (renPole ren p) a' (rest.map (renPole ren)) with
            | none => trivial
            | some y => rw [e3, e4] at ht; exact ht.elim
          | some x =>
            cases e4 : takeParts (O.rets st1) (renPole ren p) a' (rest.map (renPole ren)) with
            | none => rw [e3, e4] at ht; exact ht.elim
            | some y =>
              rw [e3, e4] at ht
              obtain ⟨a2, K⟩ := x
              obtain ⟨a2', K'⟩ := y
              obtain ⟨rfl, hA2⟩ := ht
              simp only [Option.bind_some]
              exact runOps_ren_le hi O scry n K
                (Nat.le_trans (takeParts_length e3) (Nat.le_of_succ_le_succ hn)) st1 a2 a2' tr1 hA2
        | one _ => exact ⟨rfl, rfl, rfl, hA⟩
        | two _ => exact ⟨rfl, rfl, rfl, hA⟩

/-- A body under a renaming. -/
theorem runOps_ren (hi : Inj ren) (O : Oracle σ) (scry : Noun) (ops : List Pole) (st : σ) (R R' : Regs)
    (tr : Trace) (h : RenRel ren R R') :
    RenP ren (runOps O scry st R tr ops) (runOps O scry st R' tr (ops.map (renPole ren))) :=
  runOps_ren_le hi O scry ops.length ops (Nat.le_refl _) st R R' tr h

/-- Two outcomes of a block under a renaming: the same result, or renamed stores and the renamed jump. -/
abbrev RenQ (ren : Nat → Nat) : Regs → Jmp → Regs → Jmp → Prop :=
  fun m j m' j' => RenRel ren m m' ∧ j' = renJmp ren j

theorem renJmp_ite (c : Prop) [Decidable c] (z o : Jmp) :
    renJmp ren (if c then z else o) = if c then renJmp ren z else renJmp ren o := by
  split <;> rfl

/-- A terminator under a renaming. -/
theorem finStep_ren (O : Oracle σ) (scry : Noun) (fin : Termin) (st : σ) (tr : Trace) {R R' : Regs}
    (h : RenRel ren R R') :
    ORel2 (RenQ ren) (finStep O scry fin st R tr) (finStep O scry (renFin ren fin) st R' tr) := by
  cases fin with
  | lti n r z o =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v => exact ⟨rfl, rfl, h, (renJmp_ite _ z o).symm⟩
  | clq r z o =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v => cases v <;> exact ⟨rfl, rfl, h, rfl⟩
  | eqq l r z o =>
    simp only [finStep, renFin, h.rd l, h.rd r]
    cases read l R with
    | none => trivial
    | some x =>
      cases read r R with
      | none => trivial
      | some y => exact ⟨rfl, rfl, h, (renJmp_ite _ z o).symm⟩
  | brn r z o =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v =>
      simp only [Option.bind_some]
      by_cases h0 : v = A 0
      · rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨rfl, rfl, h, rfl⟩
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : v = A 1
        · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨rfl, rfl, h, rfl⟩
        · rw [ite_eq_right h1, ite_eq_right h1]; exact rfl
  | brz r z o =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v => exact ⟨rfl, rfl, h, (renJmp_ite _ z o).symm⟩
  | hop t => exact ⟨rfl, rfl, h, rfl⟩
  | jmp a v =>
    simp only [finStep, renFin, h.mapM v]
    cases v.mapM (read · R) with
    | none => trivial
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a false vs tr scry with
      | none => trivial
      | some r => exact rfl
  | jmf a v n =>
    simp only [finStep, renFin, h.mapM v]
    cases v.mapM (read · R) with
    | none => trivial
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a false vs tr scry with
      | none => trivial
      | some r => exact rfl
  | jsp a r =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v =>
      simp only [Option.bind_some]
      cases O.call st a true [v] tr scry with
      | none => trivial
      | some r => exact rfl
  | jsf a r n =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v =>
      simp only [Option.bind_some]
      cases O.call st a true [v] tr scry with
      | none => trivial
      | some r => exact rfl
  | don r =>
    simp only [finStep, renFin, h.rd r]
    cases read r R with
    | none => trivial
    | some v => exact rfl
  | dox v n =>
    simp only [finStep, renFin, h.mapM v]
    cases v.mapM (read · R) with
    | none => trivial
    | some vs =>
      simp only [Option.bind_some]
      cases n.box vs with
      | none => trivial
      | some w => exact rfl
  | bom x => exact rfl

/-- A block without requests under a renaming. -/
theorem blockStep_ren (hi : Inj ren) (O : Oracle σ) (scry : Noun) (b : Blob) (st : σ) (tr : Trace) (j : Jmp)
    {R R' : Regs} (h : RenRel ren R R') :
    ORel2 (RenQ ren) (blockStep O scry b [] st R tr j) (blockStep O scry (renBlob ren b) [] st R' tr (renJmp ren j)) := by
  rw [blockStep_rest, blockStep_rest]
  have hp := evalPass_ren hi j.args b.par h
  show ORel2 _ ((evalPass j.args b.par R).bind _) ((evalPass (j.args.map (Option.map ren)) (b.par.map ren) R').bind _)
  cases e1 : evalPass j.args b.par R with
  | none =>
    cases e2 : evalPass (j.args.map (Option.map ren)) (b.par.map ren) R' with
    | none => trivial
    | some y => rw [e1, e2] at hp; exact hp.elim
  | some a =>
    cases e2 : evalPass (j.args.map (Option.map ren)) (b.par.map ren) R' with
    | none => rw [e1, e2] at hp; exact hp.elim
    | some a' =>
      rw [e1, e2] at hp
      have hA : RenRel ren a a' := hp
      simp only [Option.bind_some]
      show ORel2 _ ((runOps O scry st a tr b.body).bind _) ((runOps O scry st a' tr (b.body.map (renPole ren))).bind _)
      have ho := runOps_ren hi O scry b.body st a a' tr hA
      cases e3 : runOps O scry st a tr b.body with
      | none =>
        cases e4 : runOps O scry st a' tr (b.body.map (renPole ren)) with
        | none => trivial
        | some y => rw [e3, e4] at ho; exact ho.elim
      | some x =>
        cases e4 : runOps O scry st a' tr (b.body.map (renPole ren)) with
        | none => rw [e3, e4] at ho; exact ho.elim
        | some y =>
          rw [e3, e4] at ho
          obtain ⟨t, c, tr1, st1⟩ := x
          obtain ⟨t', c', tr1', st1'⟩ := y
          obtain ⟨rfl, rfl, rfl, hC⟩ := ho
          simp only [Option.bind_some]
          cases t with
          | zero v => exact finStep_ren O scry b.fin st1 tr1 hC
          | one _ => exact rfl
          | two _ => exact rfl

/-- **A run under an injective renaming of the registers**: the code with every block renamed, from the renamed
jump and a store that holds at `ren r` what the other holds at `r`, does what the code does. -/
theorem runFrom_ren (hi : Inj ren) (O : Oracle σ) (bl bl' : TM Blob) (scry : Noun)
    (hbl : ∀ k, HoonMap.get bl' k = (HoonMap.get bl k).map (renBlob ren))
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (h : RenRel ren m m') :
    runFrom O bl [] scry st m tr j = runFrom O bl' [] scry st m' tr (renJmp ren j) :=
  runFrom_sim2 (RenQ ren)
    (by
      intro a i a' i' hQ st tr
      obtain ⟨hR, e⟩ := hQ
      subst e
      show ORel2 _ _ ((HoonMap.get bl' i.there).bind _)
      rw [hbl]
      cases HoonMap.get bl i.there with
      | none => trivial
      | some b =>
        simp only [Option.map_some, Option.bind_some, List.filter_nil]
        exact blockStep_ren hi O scry b st tr i hR)
    st m m' tr j (renJmp ren j) ⟨h, rfl⟩

end Formalization.SkaModel.RunSpec
