import proofs.Sound.Run.RunSimSet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # One block on two stores that agree on a set of registers

After a failed try of a call that is no tail call, or of a deferred `%mean`, the
open code and the closed code go on with stores that differ on the registers of the call (`own`: the callee's
need, the needs of the recorded requests, what the block of the bond defines).  The blocks behind the call name
none of them ((LIVE)), so the two runs stay related on stores that agree on a SET `D` of registers.  This file
has the step for that: `RunSim.lean` sections 2 to 4 and `same_step` with a set for the bound, without the
frames.

1. `SRelD`, `evalPass_agreeD`, `fillNeed_agreeD`, `fills_agreeD`, `finStep_agreeD`.
2. `Hook.RespD`: hooks that respect stores that agree on `D`; `stepX_agreeD`: one block.
3. `PAgreeD`, `same_stepD`: the block as a step of `runSoft_sim_le`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Parameters, requests and a terminator -/

/-- Two stores after the same step: both there or both not, agreeing on `D`. -/
def SRelD (D : Nat → Prop) : Option Regs → Option Regs → Prop
  | none, none => True
  | some a, some a' => AgreeD D a a'
  | _, _ => False

theorem SRelD.cases {D : Nat → Prop} {x y : Option Regs} (h : SRelD D x y) :
    (x = none ∧ y = none) ∨ ∃ a a', x = some a ∧ y = some a' ∧ AgreeD D a a' := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y => exact h.elim
  | some x =>
    cases y with
    | none => exact h.elim
    | some y => exact Or.inr ⟨_, _, rfl, rfl, h⟩

theorem evalPassLoop_agreeD {D : Nat → Prop} :
    ∀ (args : List (Option Nat)) (par : List Nat) (m m' : Regs), AgreeD D m m' →
      (∀ r ∈ args.filterMap id, D r) → SRelD D (evalPassLoop args par m) (evalPassLoop args par m')
  | [], par, m, m', h, _ => by
    simp only [evalPassLoop]
    split
    · exact h
    · trivial
  | _ :: _, [], _, _, _, _ => trivial
  | a :: args, p :: par, m, m', h, ha => by
    have ih := fun (x x' : Regs) (hx : AgreeD D x x') => evalPassLoop_agreeD args par x x' hx
      (fun r hr => ha r (by
        cases a with
        | none => simpa using hr
        | some z => simp only [List.filterMap_cons, id]; exact List.mem_cons_of_mem _ hr))
    simp only [evalPassLoop]
    cases a with
    | none =>
      simp only [poison, Option.bind_some]
      exact ih _ _ (h.put p none)
    | some r =>
      have hrN : D r := ha r (by simp)
      simp only [move]
      rw [h r hrN]
      cases HoonMap.get m r with
      | none => trivial
      | some u =>
        simp only [Option.map_some, Option.bind_some]
        exact ih _ _ (h.put p u)

/-- **The passing of arguments of `D` to parameters.** -/
theorem evalPass_agreeD {D : Nat → Prop} (args : List (Option Nat)) (par : List Nat) (m m' : Regs)
    (h : AgreeD D m m') (ha : ∀ r ∈ args.filterMap id, D r) :
    SRelD D (evalPass args par m) (evalPass args par m') := by
  unfold evalPass
  split
  · exact evalPassLoop_agreeD args par m m' h ha
  · trivial

/-- A need met on two stores that agree on `D`: both fail or both are there and agree on `D`. -/
theorem fillNeed_agreeD {D : Nat → Prop} (f : Form) (n : Need) (v : Noun) {m m' : Regs} (h : AgreeD D m m') :
    SRelD D (fillNeed f n v m) (fillNeed f n v m') := by
  have h1 := fillNeed_isSome f n v m
  have h2 := fillNeed_isSome f n v m'
  cases e1 : fillNeed f n v m with
  | none =>
    cases e2 : fillNeed f n v m' with
    | none => trivial
    | some a2 => rw [e1] at h1; rw [e2] at h2; rw [← h2] at h1; cases h1
  | some a1 =>
    cases e2 : fillNeed f n v m' with
    | none => rw [e1] at h1; rw [e2] at h2; rw [← h2] at h1; cases h1
    | some a2 => exact fun x hx => fillNeed_rel f n v m' m a2 a1 e2 e1 x (Or.inr (h x hx))

theorem fillReq_agreeD {D : Nat → Prop} (q : Req) (m m' : Regs) (h : AgreeD D m m') :
    SRelD D (fillReq m q) (fillReq m' q) := by
  unfold fillReq
  by_cases hc : ((HoonSet.toList q.sur.lok).all fun a => (slot? a q.v).isSome) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact fillNeed_agreeD _ _ _ h
  · rw [ite_eq_right hc, ite_eq_right hc]; trivial

/-- Requests honoured on two stores that agree on `D`. -/
theorem fills_agreeD {D : Nat → Prop} :
    ∀ (l : List Req) (m m' : Regs), AgreeD D m m' → SRelD D (fills m l) (fills m' l)
  | [], _, _, h => h
  | q :: l, m, m', h => by
    rw [fills_cons, fills_cons]
    rcases (fillReq_agreeD q m m' h).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA⟩
    · rw [e1, e2]; trivial
    · rw [e1, e2]; exact fills_agreeD l a a' hA

/-- **A terminator whose registers are in `D`, on two stores that agree on `D`**: the same outcome, the stores
as they are, the next jump one of the terminator's. -/
theorem finStep_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (O : Oracle σ) (scry : Noun)
    (fin : Termin) (st : σ) (tr : Trace) (hf : ∀ x ∈ Opt.finRegs fin, D x) :
    ORel (fun a a' => a = m ∧ a' = m') (fun j => j ∈ Opt.getJmps fin)
      (finStep O scry fin st m tr) (finStep O scry fin st m' tr) := by
  have hr : ∀ s, s ∈ Opt.finRegs fin → read s m' = read s m := fun s hs => read_agreeD h (hf s hs)
  cases fin with
  | lti n r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ite_mem_pair _ z o⟩
  | clq r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
    cases v <;> simp [Opt.getJmps]
  | eqq l r z o =>
    simp only [finStep]
    rw [hr l (by simp [Opt.finRegs]), hr r (by simp [Opt.finRegs])]
    exact ORel.bind _ fun v => ORel.bind _ fun v' => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ite_mem_pair _ z o⟩
  | brn r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ?_
    split
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [Opt.getJmps]⟩
    · split
      · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [Opt.getJmps]⟩
      · exact rfl
  | brz r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    exact ORel.bind _ fun v => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ite_mem_pair _ z o⟩
  | hop t => exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [Opt.getJmps]⟩
  | jmp a v =>
    simp only [finStep]
    rw [mapM_read_agreeD h v (fun s hs => hf s (by simpa [Opt.finRegs] using hs))]
    refine ORel.bind _ fun vs => ?_
    cases O.call st a false vs tr scry with
    | none => trivial
    | some x => exact rfl
  | jmf a v _ =>
    simp only [finStep]
    rw [mapM_read_agreeD h v (fun s hs => hf s (by simpa [Opt.finRegs] using hs))]
    refine ORel.bind _ fun vs => ?_
    cases O.call st a false vs tr scry with
    | none => trivial
    | some x => exact rfl
  | jsp a r =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ?_
    cases O.call st a true [v] tr scry with
    | none => trivial
    | some x => exact rfl
  | jsf a r _ =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ?_
    cases O.call st a true [v] tr scry with
    | none => trivial
    | some x => exact rfl
  | don r =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    exact ORel.bind _ fun v => rfl
  | dox v n =>
    simp only [finStep]
    rw [mapM_read_agreeD h v (fun s hs => hf s (by simpa [Opt.finRegs] using hs))]
    exact ORel.bind _ fun vs => ORel.bind _ fun w => rfl
  | bom _ => exact rfl

/-! ## 2. One block with hooks -/

/-- What the hooks of the two sides give on entry, on stores that agree on `D`. -/
def FillRelD (D : Nat → Prop) : Option (Option Regs) → Option (Option Regs) → Prop
  | none, none => True
  | some none, some none => True
  | some (some b), some (some b') => AgreeD D b b'
  | _, _ => False

/-- What the hooks of the two sides give after the body. -/
def JumpRelD (D : Nat → Prop) (J : Jmp → Prop) : Option (Option (BOut σ)) → Option (Option (BOut σ)) → Prop
  | none, none => True
  | some none, some none => True
  | some (some x), some (some x') => BRel (AgreeD D) J x x'
  | _, _ => False

/-- **The hooks of the two sides respect stores that agree on `D`** at the block `o`. -/
structure Hook.RespD (D : Nat → Prop) (J : Jmp → Prop) (X X' : Hook σ) (o : Nat) : Prop where
  fill : ∀ a a', AgreeD D a a' → FillRelD D (X.fill o a) (X'.fill o a')
  jump : ∀ (st : σ) (tr : Trace) a a', AgreeD D a a' → JumpRelD D J (X.jump o st a tr) (X'.jump o st a' tr)

/-- Hooks that do nothing respect every set. -/
theorem Hook.RespD.inert {D : Nat → Prop} {J : Jmp → Prop} {X X' : Hook σ} {o : Nat} (h : X.Inert o)
    (h' : X'.Inert o) : Hook.RespD D J X X' o :=
  ⟨fun a a' hA => by rw [h.1 a, h'.1 a']; exact hA,
   fun st tr a a' _ => by rw [h.2 st a tr, h'.2 st a' tr]; trivial⟩

/-- **One block that names registers of `D`, on two stores that agree on `D`**, with hooks that respect `D`. -/
theorem stepX_agreeD {D : Nat → Prop} {J : Jmp → Prop} (O : Oracle σ) (scry : Noun) {X X' : Hook σ}
    (rqs : List Req) (b : Blob) (j : Jmp)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, D x) (hfin : ∀ x ∈ Opt.finRegs b.fin, D x)
    (hX : Hook.RespD D J X X' j.there) (hja : ∀ r ∈ j.args.filterMap id, D r)
    (st : σ) (m m' : Regs) (tr : Trace) (hA : AgreeD D m m') :
    ORel (AgreeD D) (fun j' => j' ∈ Opt.getJmps b.fin ∨ J j')
      (stepX O scry X b rqs st m tr j) (stepX O scry X' b rqs st m' tr j) := by
  unfold stepX
  rcases (evalPass_agreeD j.args b.par m m' hA hja).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA1⟩
  · rw [e1, e2]; trivial
  · rw [e1, e2]
    simp only [Option.bind_some]
    have hF := fills_agreeD rqs a a' hA1
    unfold fills at hF
    rcases hF.cases with ⟨f1, f2⟩ | ⟨m2, m2', f1, f2, hA2⟩
    · rw [f1, f2]; exact rfl
    · rw [f1, f2]
      simp only
      unfold restX
      have hf := hX.fill m2 m2' hA2
      cases g1 : X.fill j.there m2 with
      | none =>
        cases g2 : X'.fill j.there m2' with
        | none => trivial
        | some y => rw [g1, g2] at hf; exact hf.elim
      | some en =>
        cases g2 : X'.fill j.there m2' with
        | none => rw [g1, g2] at hf; cases en <;> exact hf.elim
        | some en' =>
          rw [g1, g2] at hf
          simp only [Option.bind_some]
          cases en with
          | none =>
            cases en' with
            | none => exact rfl
            | some _ => exact hf.elim
          | some r3 =>
            cases en' with
            | none => exact hf.elim
            | some r3' =>
              have hA3 : AgreeD D r3 r3' := hf
              simp only
              rcases (runOps_agreeD O scry b.body hbody st r3 r3' tr hA3).cases with
                ⟨k1, k2⟩ | ⟨t, c, c', tr2, st2, k1, k2, hC, _, _⟩
              · rw [k1, k2]; trivial
              · rw [k1, k2]
                simp only [Option.bind_some]
                cases t with
                | zero v =>
                  simp only
                  have hj := hX.jump st2 tr2 c c' hC
                  cases j1 : X.jump j.there st2 c tr2 with
                  | none =>
                    cases j2 : X'.jump j.there st2 c' tr2 with
                    | none => trivial
                    | some y => rw [j1, j2] at hj; exact hj.elim
                  | some w =>
                    cases j2 : X'.jump j.there st2 c' tr2 with
                    | none => rw [j1, j2] at hj; cases w <;> exact hj.elim
                    | some w' =>
                      rw [j1, j2] at hj
                      simp only [Option.bind_some]
                      cases w with
                      | none =>
                        cases w' with
                        | none =>
                          simp only
                          exact ORel.mono (fun x x' h => by rw [h.1, h.2]; exact hC) (fun _ h => Or.inl h)
                            (finStep_agreeD hC O scry b.fin st2 tr2 hfin)
                        | some _ => exact hj.elim
                      | some y =>
                        cases w' with
                        | none => exact hj.elim
                        | some y' =>
                          simp only
                          have hj' : BRel (AgreeD D) J y y' := hj
                          exact ORel.mono (x := some y) (y := some y') (fun _ _ h => h) (fun _ h => Or.inr h) hj'
                | one v => exact rfl
                | two v => exact rfl

/-! ## 3. The block as a step of `runSoft_sim_le` -/

/-- Two points of the two runs: the same state, trace and jump, stores that agree on `D`, a jump of `C`. -/
def PAgreeD (D : Nat → Prop) (C : Jmp → Prop) : Pt σ → Pt σ → Prop :=
  fun p q => p.1 = q.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2 ∧ AgreeD D p.2.1 q.2.1 ∧ C p.2.2.2

/-- **A block that both codes hold, on stores that agree on `D`**, as a step of `runSoft_sim_le` for a relation
`P` on points that holds of the points of `PAgreeD D C`. -/
theorem same_stepD {D : Nat → Prop} {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    {rq : List Req} (E : Tone × σ → Tone × σ → Prop) (hE : ∀ r, E r r) (P : Pt σ → Pt σ → Prop) (C J : Jmp → Prop)
    {j : Jmp} {b : Blob} (hb : HoonMap.get bl j.there = some b) (hb' : HoonMap.get bl' j.there = some b)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, D x) (hfin : ∀ x ∈ Opt.finRegs b.fin, D x)
    (hX : Hook.RespD D J X X' j.there) (hja : ∀ r ∈ j.args.filterMap id, D r)
    (hC : ∀ j' : Jmp, (j' ∈ Opt.getJmps b.fin ∨ J j') → C j')
    (hP : ∀ p q, PAgreeD D C p q → P p q)
    (st : σ) (m m' : Regs) (tr : Trace) (hA : AgreeD D m m') (r : Tone × σ)
    (hrun : runSoft O bl X rq scry st m tr j = some r) :
    ∃ b0 x x2 y, HoonMap.get bl j.there = some b0 ∧
      stepX O scry X b0 (rq.filter (·.o == j.there)) st m tr j = some x ∧
      Flow O scry bl X rq x x2 ∧
      runSoft O bl' X' rq scry st m' tr j = runCont (runSoft O bl' X' rq scry) y ∧
      BRelP E P x2 y := by
  have hrun' : (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j).bind
      (runCont (runSoft O bl X rq scry)) = some r := by
    rw [runSoft_eq, hb] at hrun; exact hrun
  have hrel := stepX_agreeD O scry (rq.filter (·.o == j.there)) b j hbody hfin hX hja st m m' tr hA
  cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
  | none => rw [hx] at hrun'; cases hrun'
  | some x =>
    cases hx1 : stepX O scry X' b (rq.filter (·.o == j.there)) st m' tr j with
    | none => rw [hx, hx1] at hrel; exact hrel.elim
    | some x1 =>
      rw [hx, hx1] at hrel
      have hr' : runSoft O bl' X' rq scry st m' tr j = runCont (runSoft O bl' X' rq scry) x1 := by
        rw [runSoft_eq, hb']
        simp only [Option.bind_some]
        rw [hx1]
        rfl
      refine ⟨b, x, x, x1, hb, hx, Flow.done _, hr', ?_⟩
      cases x with
      | inl r1 =>
        cases x1 with
        | inl r2 =>
          have e : r1 = r2 := hrel
          subst e
          exact hE _
        | inr _ => exact hrel.elim
      | inr p =>
        cases x1 with
        | inl _ => exact hrel.elim
        | inr q =>
          obtain ⟨st1, m1, tr1, j1⟩ := p
          obtain ⟨st1', m1', tr1', j1'⟩ := q
          obtain ⟨e1, e2, e3, hR, hJ'⟩ := hrel
          exact hP _ _ ⟨e1, e2, e3, hR, hC _ hJ'⟩

end Formalization.SkaModel.RunSpec
