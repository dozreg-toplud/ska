import lemmas.Run.RunSixNext

/-! # The law of `+fork` (track RN1, 2026-12-10)

`+fork` (Hoon line 6087) forks the goal's lazy need on a register `rc`: the sure part gets two copies that join
(`+fork-sure`), and every lazy block `ob` of a fork or bond entry gets a block that branches on a proxy of `rc`
to two kids, each with a copy of the entry's need, which join to the old body of `ob` (`+insert-hop`):

    ob:   [~ ~ %hop oi1]            :: was [~ body fin]
    oi1:  [~ ~ %brz rc k0 k1]
    k0:   [~ ~ %hop barg (regs of the copy n0)]
    barg: [(regs of the need) ~ %hop oi2]
    oi2:  [~ body fin]

1. `Keeps`, `blockStep_keep`: a block step leaves a register that nothing defines.
2. `runFrom_link`: **one link, on the code**: the run of the linked code under the request of the copy at `k0` is
   the run of the code before under the requests of the copy and of the need at `ob`, on one store, when `rc`
   holds 0.  (The request of the copy stays on the side of the code before, so that the two stores are the same
   at every block; `fork_law` drops these requests at the end, where no block names their registers.)
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. What a block step leaves alone -/

/-- The passing of arguments writes the parameters only. -/
theorem evalPassLoop_get : ∀ (args : List (Option Nat)) (par : List Nat) (m m' : Regs),
    evalPassLoop args par m = some m' → ∀ x, x ∉ par → HoonMap.get m' x = HoonMap.get m x
  | [], par, m, m', h, x, _ => by
    simp only [evalPassLoop] at h
    split at h
    · cases h; rfl
    · cases h
  | _ :: _, [], _, _, h, _, _ => by simp [evalPassLoop] at h
  | a :: args, p :: par, m, m', h, x, hx => by
    have hxp : x ≠ p := fun e => hx (by simp [e])
    have hxr : x ∉ par := fun e => hx (by simp [e])
    cases a with
    | none =>
      have h' : evalPassLoop args par (poison p m) = some m' := h
      rw [evalPassLoop_get args par _ m' h' x hxr]
      show HoonMap.get (HoonMap.put m p none) x = _
      rw [HoonMap.get_put, if_neg hxp]
    | some r =>
      have h0 : (move r p m).bind (evalPassLoop args par) = some m' := h
      cases e : move r p m with
      | none => rw [e] at h0; cases h0
      | some m1 =>
        rw [e] at h0
        have h' : evalPassLoop args par m1 = some m' := h0
        rw [evalPassLoop_get args par _ m' h' x hxr]
        unfold move at e
        cases eg : HoonMap.get m r with
        | none => rw [eg] at e; cases e
        | some u =>
          rw [eg] at e
          have e' : some (HoonMap.put m p u) = some m1 := e
          cases e'
          rw [HoonMap.get_put, if_neg hxp]

theorem evalPass_get (args : List (Option Nat)) (par : List Nat) (m m' : Regs) (h : evalPass args par m = some m')
    (x : Nat) (hx : x ∉ par) : HoonMap.get m' x = HoonMap.get m x := by
  unfold evalPass at h
  split at h
  · exact evalPassLoop_get args par m m' h x hx
  · cases h

/-- A terminator leaves the store as it is. -/
theorem finStep_store {O : Oracle σ} {scry : Noun} {fin : Termin} {st : σ} {m : Regs} {tr : Trace} {st' : σ}
    {m' : Regs} {tr' : Trace} {j' : Jmp} (h : finStep O scry fin st m tr = some (.inr (st', m', tr', j'))) :
    m' = m := by
  cases fin with
  | lti n r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
  | clq r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
  | eqq l r z o =>
    simp only [finStep] at h
    cases hl : read l m with
    | none => rw [hl] at h; cases h
    | some x =>
      rw [hl] at h; simp only [Option.bind_some] at h
      cases hr : read r m with
      | none => rw [hr] at h; cases h
      | some y =>
        rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        exact h.2.1.symm
  | brn r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
      · split at h
        · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
        · cases h
  | brz r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
  | hop t =>
    simp only [finStep, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | jmp a v =>
    simp only [finStep] at h
    cases hv : List.mapM (fun x => read x m) v with
    | none => rw [hv] at h; cases h
    | some vs =>
      rw [hv] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a false vs tr scry <;> rw [hc] at h <;> cases h
  | jmf a v n =>
    simp only [finStep] at h
    cases hv : List.mapM (fun x => read x m) v with
    | none => rw [hv] at h; cases h
    | some vs =>
      rw [hv] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a false vs tr scry <;> rw [hc] at h <;> cases h
  | jsp a r =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a true [v] tr scry <;> rw [hc] at h <;> cases h
  | jsf a r n =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a true [v] tr scry <;> rw [hc] at h <;> cases h
  | don r =>
    simp only [finStep] at h
    cases hr : read r m <;> rw [hr] at h <;> cases h
  | bom o => cases h

/-- The block defines no register `x`: `x` is no parameter of it, and its ops name registers below `x` only. -/
def Keeps (x : Nat) (b : Blob) : Prop := x ∉ b.par ∧ ∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, r < x

/-- **A block step leaves a register that the block does not define and that no request at it names.** -/
theorem blockStep_keep {O : Oracle σ} {scry : Noun} {b : Blob} {rqs : List Req} {st : σ} {m : Regs} {tr : Trace}
    {j : Jmp} {x : Nat} (hk : Keeps x b) (hrq : ∀ q ∈ rqs, x ∉ flattenNeed q.sur.ned)
    {st' : σ} {m' : Regs} {tr' : Trace} {j' : Jmp}
    (h : blockStep O scry b rqs st m tr j = some (.inr (st', m', tr', j'))) :
    HoonMap.get m' x = HoonMap.get m x := by
  unfold blockStep at h
  cases h1 : evalPass j.args b.par m with
  | none => rw [h1] at h; cases h
  | some m1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : List.foldlM fillReq m1 rqs with
    | none => rw [h2] at h; cases h
    | some m2 =>
      rw [h2] at h
      simp only [] at h
      cases h3 : runOps O scry st m2 tr b.body with
      | none => rw [h3] at h; cases h
      | some y =>
        obtain ⟨ton, rg, tr1, s1⟩ := y
        rw [h3] at h
        simp only [Option.bind_some] at h
        cases ton with
        | zero p =>
          simp only [] at h
          have e3 := finStep_store h
          subst e3
          have a3 : HoonMap.get m' x = HoonMap.get m2 x := by
            have := runOps_agree O scry b.body hk.2 st m2 m2 tr (Agree.refl x m2)
            rw [h3] at this
            exact this.2.2.2.2.1 x (Nat.le_refl x)
          rw [a3, fills_get rqs m1 m2 h2 x hrq, evalPass_get _ _ _ _ h1 x hk.1]
        | _ => cases h

/-- Two related outcomes of a block, with what the second gives of its store. -/
theorem ORel.keep {R : Regs → Regs → Prop} {J : Jmp → Prop} {P : Regs → Prop} {a b : Option (BOut σ)}
    (h : ORel R J a b) (hk : ∀ st m tr j, b = some (.inr (st, m, tr, j)) → P m) :
    ORel (fun x x' => R x x' ∧ P x') J a b := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some y => exact h.elim
  | some x =>
    cases b with
    | none => exact h.elim
    | some y =>
      cases x with
      | inl r =>
        cases y with
        | inl r' => exact h
        | inr y => exact h.elim
      | inr x =>
        cases y with
        | inl r' => exact h.elim
        | inr y =>
          obtain ⟨st, m, tr, j⟩ := x
          obtain ⟨st', m', tr', j'⟩ := y
          exact ⟨h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1, hk _ _ _ _ rfl⟩, h.2.2.2.2⟩

/-- Two related outcomes of a block, then two continuations that are the same on related stores. -/
theorem ORel.cont {R : Regs → Regs → Prop} {J : Jmp → Prop} {x y : Option (BOut σ)} (h : ORel R J x y)
    {f g : σ → Regs → Trace → Jmp → Option (Tone × σ)}
    (hrest : ∀ st a a' tr j, R a a' → J j → f st a tr j = g st a' tr j) :
    x.bind (runCont f) = y.bind (runCont g) := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact h.elim
  | some x =>
    cases y with
    | none => exact h.elim
    | some y =>
      cases x with
      | inl r =>
        cases y with
        | inl r' => have e : r = r' := h; rw [e]; rfl
        | inr y => exact h.elim
      | inr x =>
        cases y with
        | inl r' => exact h.elim
        | inr y =>
          obtain ⟨st1, a, tr1, j1⟩ := x
          obtain ⟨st1', a', tr1', j1'⟩ := y
          obtain ⟨rfl, rfl, rfl, hR, hJ⟩ := h
          exact hrest _ _ _ _ _ hR hJ

/-- A block `[~ ~ %brz r z o]` with no request at it, when `r` holds a noun: the jump taken. -/
theorem runFrom_brz {O : Oracle σ} {scry : Noun} {bl : TM Blob} {rq : List Req} (x r : Nat) (z o : Jmp)
    (hx : HoonMap.get bl x = some ⟨[], [], Termin.brz r z o⟩) (hrq : rq.filter (·.o == x) = [])
    (st : σ) (m : Regs) (tr : Trace) {c : Noun} (hr : HoonMap.get m r = some (some c)) :
    runFrom O bl rq scry st m tr ⟨[], x⟩ = runFrom O bl rq scry st m tr (if c = A 0 then z else o) := by
  rw [runFrom_eq]
  show (HoonMap.get bl x).bind _ = _
  rw [hx]
  simp only [Option.bind_some]
  rw [blockStep_nopar O scry _ rfl, hrq]
  have e : read r m = some c := by unfold read; rw [hr]
  simp [blockRest, runOps, finStep, e, runCont]

/-! ## 2. One link, on the code -/

theorem fillReq_some {m m1 : Regs} {o : Nat} {n : Need} {lok : LS} {v : Noun}
    (h : fillReq m ⟨o, ⟨n, lok⟩, v⟩ = some m1) :
    (HoonSet.toList lok).all (fun a => (slot? a v).isSome) = true ∧ fillNeed n v m = some m1 := by
  unfold fillReq at h
  split at h
  · rename_i hc; exact ⟨hc, h⟩
  · cases h

/-- A block after its parameters, when its requests give the store `m2`: the block without requests on `m2`. -/
theorem blockRest_filled (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (tr : Trace)
    {m m2 : Regs} (h : fills m rqs = some m2) :
    blockRest O scry b rqs st tr m = blockRest O scry b [] st tr m2 := by
  unfold blockRest
  unfold fills at h
  rw [h]
  rfl

/-- **One link of `+fork`, on the code.**  The code `bl` has the block `ob`, `[~ body fin]`, and at it the
requests `Y`, then the request of the copy `n0` and the request of the need `ned`, both about `v`.  The code `bl'`
has at `ob` a hop to `oi1`, which branches on `rc` to `z` or `o`; `rc` holds `c`, and `k0` is the one of the two
that is taken.  The block `k0` hops with the registers of the copy to the join `barg`, whose parameters are the
registers of `ned` and which hops to `oi2`, `[~ body fin]`; the request of the copy is at `k0`, the requests `Y`
are at `ob`.  On a set `C` of labels closed under the jumps of `bl`, where a rank falls along the jumps, the codes
and their requests are otherwise the same.  When nothing defines `rc`, the two runs from a label of `C` on one
store are the same. -/
theorem runFrom_link {rc : Nat} (C : Nat → Prop) (rank : Nat → Nat) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} {rq rq' : List Req} (ob oi1 z o k0 barg oi2 : Nat) (body : List Pole) (fin : Termin)
    (n0 ned : Need) (lok : LS) (v c : Noun) (Y : List Req)
    (hob : HoonMap.get bl ob = some ⟨[], body, fin⟩)
    (hob' : HoonMap.get bl' ob = some ⟨[], [], Termin.hop ⟨[], oi1⟩⟩)
    (hoi1 : HoonMap.get bl' oi1 = some ⟨[], [], Termin.brz rc ⟨[], z⟩ ⟨[], o⟩⟩)
    (hsel : (if c = A 0 then z else o) = k0)
    (hk0 : HoonMap.get bl' k0 = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, barg⟩⟩)
    (hbarg : HoonMap.get bl' barg = some ⟨flattenNeed ned, [], Termin.hop ⟨[], oi2⟩⟩)
    (hoi2 : HoonMap.get bl' oi2 = some ⟨[], body, fin⟩)
    (hbl : ∀ x, C x → x ≠ ob → HoonMap.get bl' x = HoonMap.get bl x)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → Keeps rc b ∧ ∀ t ∈ finTargets b.fin, C t ∧ rank t < rank x)
    (hrq : ∀ x, C x → x ≠ ob → ∀ m, fills m (rq'.filter (·.o == x)) = fills m (rq.filter (·.o == x)))
    (hrq1 : rq'.filter (·.o == oi1) = []) (hrqb : rq'.filter (·.o == barg) = [])
    (hrq2 : rq'.filter (·.o == oi2) = []) (hrqk : rq'.filter (·.o == k0) = [⟨k0, ⟨n0, lok⟩, v⟩])
    (hrqo' : rq'.filter (·.o == ob) = Y)
    (hrqo : ∀ m, fills m (rq.filter (·.o == ob)) = fills m (Y ++ [⟨ob, ⟨n0, lok⟩, v⟩, ⟨ob, ⟨ned, lok⟩, v⟩]))
    (hs : Shape n0 ned) (hnd0 : (flattenNeed n0).Nodup) (hd : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned)
    (hrc0 : rc ∉ flattenNeed n0) (hrcn : rc ∉ flattenNeed ned)
    (hkrq : ∀ q ∈ rq', C q.o → rc ∉ flattenNeed q.sur.ned) :
    ∀ (n : Nat) (j : Jmp) (st : σ) (m : Regs) (tr : Trace), rank j.there < n → C j.there →
      HoonMap.get m rc = some (some c) →
      runFrom O bl rq scry st m tr j = runFrom O bl' rq' scry st m tr j := by
  have hsel' : (if c = A 0 then (⟨[], z⟩ : Jmp) else ⟨[], o⟩) = ⟨[], k0⟩ := by
    rw [← hsel]; split <;> rfl
  intro n
  induction n with
  | zero => intro j st m tr h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro j st m tr hn hC hP
    by_cases hx : j.there = ob
    · -- the block `ob`: the detour
      obtain ⟨args, x⟩ := j
      have hx' : x = ob := hx
      subst hx'
      have hC' : C x := hC
      have hn' : rank x < n + 1 := hn
      obtain ⟨hkp, hcl⟩ := hreg _ _ hC' hob
      cases args with
      | cons a as =>
        have e : ∀ (mm : Regs), evalPass (a :: as) [] mm = none := fun mm => by
          unfold evalPass; split <;> rfl
        rw [runFrom_eq, runFrom_eq (bl := bl')]
        show (HoonMap.get bl x).bind _ = (HoonMap.get bl' x).bind _
        rw [hob, hob']
        simp only [Option.bind_some, blockStep_rest, e, Option.bind_none]
      | nil =>
        have hYmem : ∀ q ∈ Y, q ∈ rq' ∧ q.o = x := fun q hq => by
          have hq' : q ∈ rq'.filter (·.o == x) := by rw [hrqo']; exact hq
          exact ⟨(List.mem_filter.1 hq').1, beq_iff_eq.1 (List.mem_filter.1 hq').2⟩
        have hold : runFrom O bl rq scry st m tr ⟨[], x⟩ =
            (blockRest O scry ⟨[], body, fin⟩ (rq.filter (·.o == x)) st tr m).bind
              (runCont (runFrom O bl rq scry)) := by
          rw [runFrom_eq]
          show (HoonMap.get bl x).bind _ = _
          rw [hob]
          simp only [Option.bind_some]
          rw [blockStep_nopar O scry _ rfl]
        have hP1 : ∀ a1, fills m Y = some a1 → HoonMap.get a1 rc = some (some c) := fun a1 e => by
          rw [fills_get Y m a1 e rc (fun q hq => hkrq q (hYmem q hq).1 (by rw [(hYmem q hq).2]; exact hC'))]
          exact hP
        have hnew : runFrom O bl' rq' scry st m tr ⟨[], x⟩ =
            match fills m Y with
            | none => some (Tone.two tr, st)
            | some a1 =>
              match fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩ with
              | none => some (Tone.two tr, st)
              | some m1 => (evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1).bind fun m2 =>
                  runFrom O bl' rq' scry st m2 tr ⟨[], oi2⟩ := by
          rw [runFrom_hop_block x _ hob', hrqo']
          cases e1 : fills m Y with
          | none => rfl
          | some a1 =>
            show runFrom O bl' rq' scry st a1 tr ⟨[], oi1⟩ =
              match fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩ with
              | none => some (Tone.two tr, st)
              | some m1 => (evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1).bind fun m2 =>
                  runFrom O bl' rq' scry st m2 tr ⟨[], oi2⟩
            rw [runFrom_brz oi1 rc _ _ hoi1 hrq1 st a1 tr (hP1 a1 e1), hsel',
              runFrom_hop_block k0 _ hk0, hrqk, fills_one]
            cases e2 : fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩ with
            | none => rfl
            | some m1 =>
              show runFrom O bl' rq' scry st m1 tr ⟨(flattenNeed n0).map some, barg⟩ = _
              rw [runFrom_join_block barg _ _ _ hbarg hrqb]
        have hfo : fills m (rq.filter (·.o == x)) = (fills m Y).bind fun a1 =>
            (fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩).bind fun m1 => fillReq m1 ⟨x, ⟨ned, lok⟩, v⟩ := by
          rw [hrqo, fills_append]
          congr 1; funext a1
          rw [fills_cons]
          show (fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩).bind _ = _
          congr 1; funext m1
          exact fills_one m1 _
        rw [hold, hnew]
        cases e1 : fills m Y with
        | none =>
          have hm : fills m (rq.filter (·.o == x)) = none := by rw [hfo, e1]; rfl
          have hold' : blockRest O scry ⟨[], body, fin⟩ (rq.filter (·.o == x)) st tr m =
              some (.inl (Tone.two tr, st)) := by
            unfold blockRest; unfold fills at hm; rw [hm]
          rw [hold']; rfl
        | some a1 =>
          show _ = match fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩ with
            | none => some (Tone.two tr, st)
            | some m1 => (evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1).bind fun m2 =>
                runFrom O bl' rq' scry st m2 tr ⟨[], oi2⟩
          cases e2 : fillReq a1 ⟨k0, ⟨n0, lok⟩, v⟩ with
          | none =>
            have hm : fills m (rq.filter (·.o == x)) = none := by
              rw [hfo, e1]; simp only [Option.bind_some, e2, Option.bind_none]
            have hold' : blockRest O scry ⟨[], body, fin⟩ (rq.filter (·.o == x)) st tr m =
                some (.inl (Tone.two tr, st)) := by
              unfold blockRest; unfold fills at hm; rw [hm]
            rw [hold']; rfl
          | some m1 =>
            obtain ⟨hc, hf0⟩ := fillReq_some e2
            have hh : Holds n0 v m1 := holds_fill n0 v a1 m1 hf0 hnd0
            have hp := pass_need hs v m1 hh hd
            have hsome := shape_isSome hs v a1 m1
            rw [hf0] at hsome
            cases e3 : fillNeed ned v m1 with
            | none => rw [e3] at hsome; cases hsome
            | some m2 =>
              rw [e3] at hp
              have hm : fills m (rq.filter (·.o == x)) = some m2 := by
                rw [hfo, e1]
                simp only [Option.bind_some, e2]
                unfold fillReq
                rw [if_pos hc]
                exact e3
              have hP2 : HoonMap.get m2 rc = some (some c) := by
                rw [fillNeed_get ned v m1 m2 e3 rc hrcn, fillNeed_get n0 v a1 m1 hf0 rc hrc0]
                exact hP1 a1 e1
              show _ = (evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1).bind fun m2 =>
                  runFrom O bl' rq' scry st m2 tr ⟨[], oi2⟩
              rw [hp]
              show _ = runFrom O bl' rq' scry st m2 tr ⟨[], oi2⟩
              rw [runFrom_eq (bl := bl')]
              show _ = (HoonMap.get bl' oi2).bind _
              rw [hoi2]
              simp only [Option.bind_some]
              rw [blockStep_nopar O scry _ rfl, hrq2, blockRest_filled O scry _ _ st tr hm]
              cases e : blockRest O scry ⟨[], body, fin⟩ [] st tr m2 with
              | none => rfl
              | some y =>
                cases y with
                | inl r => rfl
                | inr y =>
                  obtain ⟨st1, a, tr1, j1⟩ := y
                  show runFrom O bl rq scry st1 a tr1 j1 = runFrom O bl' rq' scry st1 a tr1 j1
                  have e' := (blockStep_nopar O scry ⟨[], body, fin⟩ rfl [] st m2 tr 0).trans e
                  have ht := hcl _ (blockStep_target e')
                  exact ih j1 st1 a tr1 (by omega) ht.1
                    (by rw [blockStep_keep hkp (fun q hq => by cases hq) e']; exact hP2)
    · -- any other block: the same block on both sides
      cases hb : HoonMap.get bl j.there with
      | none =>
        rw [runFrom_eq, runFrom_eq (bl := bl'), hbl _ hC hx, hb]
        rfl
      | some bx =>
        obtain ⟨hkp, hcl⟩ := hreg _ bx hC hb
        rw [runFrom_eq, runFrom_eq (bl := bl'), hbl _ hC hx, hb]
        simp only [Option.bind_some]
        rw [← blockStep_congr (hrq _ hC hx) st m tr j]
        cases e : blockStep O scry bx (rq'.filter (·.o == j.there)) st m tr j with
        | none => rfl
        | some y =>
          cases y with
          | inl r => rfl
          | inr y =>
            obtain ⟨st1, a, tr1, j1⟩ := y
            show runFrom O bl rq scry st1 a tr1 j1 = runFrom O bl' rq' scry st1 a tr1 j1
            have ht := hcl _ (blockStep_target e)
            exact ih j1 st1 a tr1 (by omega) ht.1
              (by
                rw [blockStep_keep hkp (fun q hq => hkrq q (List.mem_filter.1 hq).1
                  (by rw [beq_iff_eq.1 (List.mem_filter.1 hq).2]; exact hC)) e]
                exact hP)

end Formalization.SkaModel.RunSpec
