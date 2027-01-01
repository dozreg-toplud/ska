import proofs.Total.CoCtx

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The two views of the compiler across `+coerce-lazy` are a `CoDec` (`CoerceMid` (c))

Under the context `CoCtx` (`CoCtx.lean`) the view of the walk `preViewN nex s1` and the view behind
`+coerce-lazy` `midView s3.g m giv (reqOps s3.soft)` are cut in the pieces of `CoDec.lean`:

* `coPn s1 St k`: the ops of the steps in front of block `k`, proxies read as their bases;
* `coPc nex s1 St k`: the fills of the entries at `k` (`entOwn`) and at the soft labels of the call whose head is
  `k` (`entSoft`), the body of the block of the walk, the cell tests and the fills of the old requests and of the
  new ones (`newQ`).

* `coC nex s1 St x r`: `r` is a destination of the front of ANOTHER block that is there at the entry of block `x`
  (the registers that `+whole-pre` conses are read so).  Two kinds: `x` is neither block 0 nor the block `m` of
  `then.nex` and `r` is a destination of the front of `m` (block 0 hops to `m` and to nothing else, so every other
  block is entered behind `m`); or `x` is the bond of an open call and `r` is a destination of the front of the
  head block of the call (the head is the one block that jumps to the bond, `CoCtx.bpred`, and `then.nex` is no
  bond, `CoCtx.thnb`).

**`CoCtx.dec`** is the `CoDec`, **`CoCtx.onceF`** the `CoOnce`, and **`CoCtx.view`** the clause `view` of `MidN`:
`GInv (fun _ => False) (midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft)) 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Lazy

/-! ## Small facts -/

theorem map_fixC {u : Nat → Nat} : ∀ (l : List Nat), (∀ x ∈ l, u x = x) → l.map u = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a List.mem_cons_self, map_fixC l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem mem_entOwn {nex : NextL LS} {s : GenSf TM} {k r : Nat} (h : r ∈ entOwn nex s k) :
    ∃ ent ∈ nex.laz.ents, softHome s ent.o = none ∧ ent.o = k ∧ r ∈ flattenNeed ent.sure.ned := by
  unfold entOwn at h
  obtain ⟨ent, he, hr⟩ := List.mem_flatMap.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  have h3 : softHome s ent.o = none ∧ ent.o = k := by simpa using h2
  exact ⟨ent, h1, h3.1, h3.2, hr⟩

theorem mem_entSoft {nex : NextL LS} {s : GenSf TM} {k r : Nat} (h : r ∈ entSoft nex s k) :
    ∃ ent ∈ nex.laz.ents, softHome s ent.o = some k ∧ r ∈ flattenNeed ent.sure.ned := by
  unfold entSoft at h
  obtain ⟨ent, he, hr⟩ := List.mem_flatMap.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  have h3 : softHome s ent.o = some k := by simpa using h2
  exact ⟨ent, h1, h3, hr⟩

theorem softHome_some {s : GenSf TM} {o k : Nat} (h : softHome s o = some k) :
    ∃ p c, HoonMap.get s.sofp o = some p ∧ HoonMap.get s.soft p.o = some c ∧ c.head = k := by
  unfold softHome at h
  cases hp : HoonMap.get s.sofp o with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    have h' : (HoonMap.get s.soft p.o).map (·.head) = some k := h
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨p, c, rfl, hc, e⟩

/-- An op of the fills of a list of requests is an `%imm`. -/
theorem fills_imm {Q : List (Nat × Need × Nat × Nat)} {op : Pole}
    (h : op ∈ Q.flatMap fun q => fillOps (flattenNeed q.2.1)) : ∃ y, op = Pole.imm (A 0) y := by
  obtain ⟨q, _, hop⟩ := List.mem_flatMap.1 h
  obtain ⟨y, _, e⟩ := List.mem_map.1 hop
  exact ⟨y, e.symm⟩

theorem fillsOf_imm {sf : TM SoftCall} {k : Nat} {op : Pole} (h : op ∈ fillsOf sf k) :
    ∃ y, op = Pole.imm (A 0) y := by
  obtain ⟨p, _, hop⟩ := List.mem_flatMap.1 h
  exact fills_imm hop

theorem reads_ren_imm (ρ : Nat → Nat) (y : Nat) : aliasReads (renPole ρ (Pole.imm (A 0) y)) = [] := by
  have h := aliasReads_ren_perm ρ (Pole.imm (A 0) y)
  rw [reads_imm, List.map_nil] at h
  exact h.eq_nil

theorem reads_ren_cel {ρ : Nat → Nat} {p r : Nat} (h : r ∈ aliasReads (renPole ρ (Pole.cel p))) : r = ρ p := by
  have h1 := (aliasReads_ren_perm ρ (Pole.cel p)).subset h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
  rw [reads_cel hy]

/-! ## The pieces -/

/-- The ops of the steps in front of block `k`, proxies read as their bases. -/
def coPn (s1 : GenSf TM) (St : List CoStep) (k : Nat) : List Pole :=
  (coP St k).map (renPole (unproxy s1.g.cond))

/-- The pieces of block `k` (see `CoDec.lean`). -/
def coPc (nex : NextL LS) (s1 : GenSf TM) (St : List CoStep) (k : Nat) : CoPc where
  EO := entOwn nex s1 k
  ES := entSoft nex s1 k
  M := (((HoonMap.get s1.g.blocks k).map fun b => b.body).getD []).map (renPole (unproxy s1.g.cond))
  C := (celsOf s1.soft k).map (renPole (unproxy s1.g.cond))
  CQ := ((newQ s1.soft (coQ St) k).map fun q => Pole.cel q.1).map (renPole (unproxy s1.g.cond))
  Fl := (fillsOf s1.soft k).map (renPole (unproxy s1.g.cond))
  FQ := ((newQ s1.soft (coQ St) k).flatMap fun q => fillOps (flattenNeed q.2.1)).map
    (renPole (unproxy s1.g.cond))

/-- **A destination of the front of another block that is there at the entry of block `x`** (see the head of the
file). -/
def coC (nex : NextL LS) (s1 : GenSf TM) (St : List CoStep) (x r : Nat) : Prop :=
  x ≠ 0 ∧ ((x ≠ nex.th.there ∧ r ∈ dsts (coP St nex.th.there)) ∨
    ∃ c, HoonMap.get s1.soft x = some c ∧ r ∈ dsts (coP St c.head))

variable {nex : NextL LS} {s1 s3 : GenSf TM} {nedF : Need} {g2 : Comp.Gen TM} {St : List CoStep}

theorem coPc_old {k : Nat} {b1 : Blob} (h1 : HoonMap.get s1.g.blocks k = some b1) :
    (coPc nex s1 St k).old = fillOps (entOwn nex s1 k) ++
      (b1.body ++ reqOps s1.soft k).map (renPole (unproxy s1.g.cond)) ++ fillOps (entSoft nex s1 k) := by
  simp [coPc, CoPc.old, h1, reqOps_split, List.append_assoc]

theorem CoCtx.newEq (X : CoCtx nex s1 s3 nedF g2 St) {k : Nat} {b1 : Blob}
    (h1 : HoonMap.get s1.g.blocks k = some b1) :
    ((coP St k ++ b1.body) ++ reqOps s3.soft k).map (renPole (unproxy s1.g.cond)) =
      (coPc nex s1 St k).new (coPn s1 St k) := by
  rw [reqOps_split, cels_addQ X.soft3 X.hinj k, fills_addQ X.soft3 X.hinj k]
  simp [coPc, coPn, CoPc.new, h1, List.append_assoc]

/-- A block of the view behind `+coerce-lazy` is a block of the walk with the front and the requests behind. -/
theorem CoCtx.midBlk (X : CoCtx nex s1 s3 nedF g2 St) {k : Nat} {b' : Blob} (hk : k ≠ 0)
    (hb' : midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) k = some b') :
    ∃ b1, HoonMap.get s1.g.blocks k = some b1 ∧
      b' = ⟨b1.par.map (unproxy s1.g.cond),
        ((coP St k ++ b1.body) ++ reqOps s3.soft k).map (renPole (unproxy s1.g.cond)),
        renFin (unproxy s1.g.cond) b1.fin⟩ := by
  unfold midView at hb'
  rw [ite_eq_right hk, X.blocks3 k, X.cond3] at hb'
  cases h1 : HoonMap.get s1.g.blocks k with
  | none => rw [h1] at hb'; cases hb'
  | some b1 =>
    rw [h1] at hb'
    cases hb'
    exact ⟨b1, rfl, rfl⟩

theorem CoCtx.midSome (X : CoCtx nex s1 s3 nedF g2 St) {k : Nat}
    (h : (HoonMap.get s1.g.blocks k).isSome = true) :
    k ≠ 0 ∧ ∃ b', midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) k = some b' := by
  obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.mp h
  have hk : k ≠ 0 := by have := X.lab k b1 h1; omega
  refine ⟨hk, ?_⟩
  unfold midView
  rw [ite_eq_right hk, X.blocks3 k, h1]
  exact ⟨_, rfl⟩

theorem CoCtx.th_eq (X : CoCtx nex s1 s3 nedF g2 St) : nex.th = ⟨[], nex.th.there⟩ := by
  have h := X.thargs
  cases hth : nex.th with
  | mk a t =>
    rw [hth] at h
    have h' : a = [] := h
    subst h'
    rfl

/-! ## The registers of the fronts and of the new requests -/

/-- The base of a register of the need, or of a new register, is the register. -/
theorem CoCtx.fix (X : CoCtx nex s1 s3 nedF g2 St) {a : Nat} (h : a ∈ needRegs nex ∨ s1.g.re ≤ a) :
    unproxy s1.g.cond a = a := unproxy_none (X.newFix h)

theorem CoCtx.fixD (X : CoCtx nex s1 s3 nedF g2 St) {a : Nat} (h : a ∈ coD St) : unproxy s1.g.cond a = a :=
  X.fix ((X.dClass h).imp id fun h2 => Nat.le_trans X.re2 h2)

theorem CoCtx.dstsPn (X : CoCtx nex s1 s3 nedF g2 St) (k : Nat) : dsts (coPn s1 St k) = dsts (coP St k) := by
  unfold coPn
  rw [dsts_ren]
  exact map_fixC _ fun x hx => X.fixD (mem_coD_ops hx)

/-- The new requests of a head block are those of the steps at one call, or there is none. -/
theorem CoCtx.newQ_eq (X : CoCtx nex s1 s3 nedF g2 St) (k : Nat) :
    (∃ x c, HoonMap.get s1.soft x = some c ∧ c.head = k ∧ newQ s1.soft (coQ St) k = coQ St x) ∨
      newQ s1.soft (coQ St) k = [] := by
  by_cases hex : ∃ x e, HoonMap.get s1.soft x = some e ∧ e.head = k
  · obtain ⟨x, e, hx, rfl⟩ := hex
    exact Or.inl ⟨x, e, hx, rfl, newQ_some X.hinj hx⟩
  · exact Or.inr (newQ_none fun x e hx hh => hex ⟨x, e, hx, hh⟩)

theorem CoCtx.newQ_coD (X : CoCtx nex s1 s3 nedF g2 St) {k r : Nat}
    (h : r ∈ reqRegs (newQ s1.soft (coQ St) k)) : r ∈ coD St := by
  rcases X.newQ_eq k with ⟨x, c, -, -, e⟩ | e
  · rw [e] at h
    exact mem_coD_req h
  · rw [e] at h
    cases h

theorem CoCtx.dstsFQ (X : CoCtx nex s1 s3 nedF g2 St) (k : Nat) :
    dsts (coPc nex s1 St k).FQ = reqRegs (newQ s1.soft (coQ St) k) := by
  show dsts (((newQ s1.soft (coQ St) k).flatMap fun q => fillOps (flattenNeed q.2.1)).map
    (renPole (unproxy s1.g.cond))) = _
  rw [dsts_ren, dsts_fills]
  exact map_fixC _ fun x hx => X.fixD (X.newQ_coD hx)

theorem CoCtx.mem_front (X : CoCtx nex s1 s3 nedF g2 St) {k r : Nat} :
    r ∈ dsts (coPn s1 St k ++ (coPc nex s1 St k).FQ) ↔
      r ∈ dsts (coP St k) ∨ r ∈ reqRegs (newQ s1.soft (coQ St) k) := by
  rw [dsts_append, List.mem_append, X.dstsPn, X.dstsFQ]

/-- A destination of a front or of a new fill is a register of the need or a new register. -/
theorem CoCtx.frontClass (X : CoCtx nex s1 s3 nedF g2 St) {k r : Nat}
    (h : r ∈ dsts (coPn s1 St k ++ (coPc nex s1 St k).FQ)) : r ∈ needRegs nex ∨ g2.re ≤ r := by
  rcases X.mem_front.1 h with h | h
  · exact X.dClass (mem_coD_ops h)
  · exact X.dClass (X.newQ_coD h)

/-- The block that a step puts its ops in front of is a block. -/
theorem CoCtx.stepBlk (X : CoCtx nex s1 s3 nedF g2 St) {e : CoStep} (he : e ∈ St) :
    (HoonMap.get s1.g.blocks (coBlk e.sof e.o)).isSome = true := by
  cases hk : e.kon with
  | true =>
    obtain ⟨h1, -, -, h4⟩ := X.stepKon he hk
    rw [h1]
    exact h4
  | false =>
    obtain ⟨hs, hc⟩ := X.stepAll e he hk
    rcases hc with ⟨ho, -⟩ | ⟨ent, hent, ho, -⟩
    · rw [hs, ho, X.thplain]
      exact X.thblk
    · rw [hs, ho]
      cases hp : HoonMap.get s1.sofp ent.o with
      | none => exact X.entPlain ent hent hp
      | some p => exact (X.entSoftL ent hent p hp).2

/-- A block with a front is a block of the code, so it is not block 0. -/
theorem CoCtx.frontBlk (X : CoCtx nex s1 s3 nedF g2 St) {k r : Nat} (h : r ∈ dsts (coP St k)) :
    (HoonMap.get s1.g.blocks k).isSome = true ∧ k ≠ 0 := by
  obtain ⟨e, he, hk, -⟩ := ops_step h
  have hb := X.stepBlk he
  rw [hk] at hb
  obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨hb, by have := X.lab k b1 h1; omega⟩

/-- No step is at block 0: its front is empty. -/
theorem CoCtx.front0 (X : CoCtx nex s1 s3 nedF g2 St) : coP St 0 = [] := by
  unfold coP
  rw [List.flatMap_eq_nil_iff]
  intro e he
  by_cases hk : coBlk e.sof e.o = 0
  · exfalso
    have hb := X.stepBlk he
    rw [hk] at hb
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.mp hb
    have := X.lab 0 b1 h1
    omega
  · rw [ite_eq_right hk]

/-- An open call behind `+coerce-lazy` is an open call of the walk with the same head. -/
theorem CoCtx.soft3_head (X : CoCtx nex s1 s3 nedF g2 St) {x : Nat} {c : SoftCall}
    (h : HoonMap.get s1.soft x = some c) : ∃ c3, HoonMap.get s3.soft x = some c3 ∧ c3.head = c.head :=
  ⟨addQ (coQ St x) c, by rw [X.soft3 x, h]; rfl, rfl⟩

/-- `then.nex` is no bond of an open call of the walk. -/
theorem CoCtx.thnb1 (X : CoCtx nex s1 s3 nedF g2 St) : HoonMap.get s1.soft nex.th.there = none := by
  cases h : HoonMap.get s1.soft nex.th.there with
  | none => rfl
  | some c =>
    obtain ⟨c3, h3, -⟩ := X.soft3_head h
    rw [X.thnb] at h3
    cases h3

/-- **The head block is the one block that jumps to the bond**: a jump of a block of the view behind
`+coerce-lazy` to the bond of an open call leaves the head block of that call. -/
theorem CoCtx.bondPred (X : CoCtx nex s1 s3 nedF g2 St) {x : Nat} {b' : Blob} {j : Jmp} (hx : x ≠ 0)
    (hb' : midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) x = some b') (hj : j ∈ getJmps b'.fin)
    {c : SoftCall} (hc : HoonMap.get s1.soft j.there = some c) : c.head = x := by
  obtain ⟨b1, h1, rfl⟩ := X.midBlk hx hb'
  obtain ⟨c3, h3, hh⟩ := X.soft3_head hc
  have hb3 : HoonMap.get s3.g.blocks x = some (addB (coP St x) b1) := by rw [X.blocks3 x, h1]; rfl
  rw [← hh]
  exact X.bpred x _ hb3 j.there (renFin_tgt hj) c3 h3

/-- **`coC` is a local availability of the view behind `+coerce-lazy`**: what is there at the target of a jump is
there at its source, or the front of the source defines it. -/
theorem CoCtx.cEdge (X : CoCtx nex s1 s3 nedF g2 St) {x : Nat} {b' : Blob} {j : Jmp}
    (hb' : midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) x = some b') (hj : j ∈ getJmps b'.fin)
    {r : Nat} (hr : coC nex s1 St j.there r) : coC nex s1 St x r ∨ r ∈ dsts (coPn s1 St x) := by
  obtain ⟨hj0, hr⟩ := hr
  by_cases hx : x = 0
  · -- block 0 hops to `then.nex`, which is no bond
    subst hx
    exfalso
    unfold midView at hb'
    rw [ite_eq_left rfl] at hb'
    cases hb'
    have e : j = ⟨[], nex.th.there⟩ := hop_jmp hj
    subst e
    rcases hr with ⟨hm, -⟩ | ⟨c, hc, -⟩
    · exact hm rfl
    · have hc' : HoonMap.get s1.soft nex.th.there = some c := hc
      rw [X.thnb1] at hc'
      cases hc'
  · rcases hr with ⟨-, hr⟩ | ⟨c, hc, hr⟩
    · by_cases hm : x = nex.th.there
      · refine Or.inr ?_
        rw [X.dstsPn, hm]
        exact hr
      · exact Or.inl ⟨hx, Or.inl ⟨hm, hr⟩⟩
    · refine Or.inr ?_
      rw [X.dstsPn, ← X.bondPred hx hb' hj hc]
      exact hr

/-- The step of an entry at a block: its registers are defined by the front of the block. -/
theorem CoCtx.plainCover (X : CoCtx nex s1 s3 nedF g2 St) {e : CoStep} (he : e ∈ St) (hs : e.sof = none) {r : Nat}
    (hr : r ∈ e.need) : r ∈ dsts (coP St e.o) := by
  rcases X.stepCover he hr with h | h
  · have := step_ops he h
    rw [hs] at this
    exact this
  · rw [X.fold.noq e he hs] at h
    cases h

/-! ## The instance -/

/-- **The two views are a `CoDec`.** -/
theorem CoCtx.dec (X : CoCtx nex s1 s3 nedF g2 St) :
    CoDec (preViewN nex s1) (midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft)) nex.th.there
      (flattenNeed nex.laz.sure.ned) (flattenNeed nedF) (coPn s1 St) (coPc nex s1 St) (coC nex s1 St) := by
  -- an entry at a soft label of a call: the head block of the call hops to the bond
  have softEnt : ∀ k r, r ∈ entSoft nex s1 k → ∃ ent ∈ nex.laz.ents, ∃ p c, HoonMap.get s1.sofp ent.o = some p ∧
      HoonMap.get s1.soft p.o = some c ∧ c.head = k ∧ r ∈ flattenNeed ent.sure.ned ∧
      ∃ b, HoonMap.get s1.g.blocks k = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩ := by
    intro k r hr
    obtain ⟨ent, hent, hh, hrn⟩ := mem_entSoft hr
    obtain ⟨p, c, hp, hc, rfl⟩ := softHome_some hh
    exact ⟨ent, hent, p, c, hp, hc, rfl, hrn, X.hP.bond ent hent p c hp hc⟩
  -- a register that a step reads at the bond of a call, consed in front of the head block of the call
  have bondRd : ∀ k x, k ≠ 0 → BondRd ({ s1 with g := g2 } : GenSf TM) St k x → coC nex s1 St k x := by
    rintro k x hk ⟨e, -, p, c, -, -, hc, hx⟩
    exact ⟨hk, Or.inr ⟨c, hc, hx⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- g0
    unfold preViewN
    rw [ite_eq_left rfl, ← X.th_eq]
  · -- g0'
    unfold midView
    rw [ite_eq_left rfl]
  · -- dec
    intro k hk b' hb'
    obtain ⟨b1, h1, rfl⟩ := X.midBlk hk hb'
    refine ⟨?_, X.newEq h1⟩
    unfold preViewN
    rw [ite_eq_right hk, h1, coPc_old h1]
    rfl
  · -- dec'
    intro k hk b hb
    unfold preViewN at hb
    rw [ite_eq_right hk] at hb
    cases h1 : HoonMap.get s1.g.blocks k with
    | none => rw [h1] at hb; cases hb
    | some b1 => exact (X.midSome (by rw [h1]; rfl)).2
  · -- eo
    intro k r hr
    obtain ⟨ent, hent, hh, rfl, hrn⟩ := mem_entOwn hr
    have hp : HoonMap.get s1.sofp ent.o = none := by
      cases hp : HoonMap.get s1.sofp ent.o with
      | none => rfl
      | some p =>
        obtain ⟨⟨c, hc⟩, -⟩ := X.entSoftL ent hent p hp
        unfold softHome at hh
        rw [hp] at hh
        have hh' : (HoonMap.get s1.soft p.o).map (·.head) = none := hh
        rw [hc] at hh'
        cases hh'
    obtain ⟨e, he, ho, hn, hs⟩ := X.stepEnt ent hent
    rw [X.dstsPn, ← ho]
    exact X.plainCover he (by rw [hs, hp]) (by rw [hn]; exact hrn)
  · -- c
    intro k op hop
    obtain ⟨op0, h0, rfl⟩ := List.mem_map.1 hop
    obtain ⟨x, e, q, -, -, -, rfl⟩ := mem_celsOf h0
    rw [aliasDst_ren]
    rfl
  · -- cq
    intro k op hop
    obtain ⟨op0, h0, rfl⟩ := List.mem_map.1 hop
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h0
    refine ⟨by rw [aliasDst_ren]; rfl, fun r hr => ?_⟩
    obtain ⟨x, e, hx, hek, hqx⟩ := mem_newQ hq
    -- the head block `k` of the call is a block: the request is that of an entry at a soft label of the call
    have hk0 : k ≠ 0 := by
      obtain ⟨st, hst, hsx, -⟩ : ∃ st ∈ St, st.sof.map (·.o) = some x ∧ q ∈ st.Q := by
        obtain ⟨st, hst, hq'⟩ := List.mem_flatMap.1 hqx
        by_cases hk : st.sof.map (·.o) = some x
        · rw [ite_eq_left hk] at hq'
          exact ⟨st, hst, hk, hq'⟩
        · rw [ite_eq_right hk] at hq'
          cases hq'
      obtain ⟨hs, hc⟩ := X.stepAll st hst (X.stepSoft hst hsx)
      rcases hc with ⟨ho, -⟩ | ⟨ent, hent, ho, -⟩
      · rw [hs, ho, X.thplain] at hsx
        cases hsx
      · rw [hs, ho] at hsx
        obtain ⟨p, hp, hpo⟩ := Option.map_eq_some_iff.mp hsx
        have hpo' : p.o = x := hpo
        obtain ⟨b, hb, -⟩ := X.hP.bond ent hent p e hp (by rw [hpo']; exact hx)
        have := X.lab e.head b hb
        omega
    rw [reads_ren_cel hr]
    rcases X.fold.srcQ x q hqx with hsrc | hsrc | hsrc
    · rw [X.fix (Or.inr (X.gfr _ hsrc).1)]
      exact Or.inl hsrc
    · rw [X.fixD (mem_coD_ops hsrc)]
      by_cases hm : k = nex.th.there
      · refine Or.inr (Or.inl ?_)
        rw [X.dstsPn, hm]
        exact hsrc
      · exact Or.inr (Or.inr ⟨hk0, Or.inl ⟨hm, hsrc⟩⟩)
    · obtain ⟨st, -, p, c, -, -, hc, hd⟩ := hsrc
      have hc' : HoonMap.get s1.soft x = some c := hc
      rw [hx] at hc'
      cases hc'
      rw [X.fixD (mem_coD_ops hd)]
      refine Or.inr (Or.inl ?_)
      rw [X.dstsPn, ← hek]
      exact hd
  · -- fl
    intro k op hop
    obtain ⟨op0, h0, rfl⟩ := List.mem_map.1 hop
    obtain ⟨y, rfl⟩ := fillsOf_imm h0
    exact reads_ren_imm _ y
  · -- fq
    intro k op hop
    obtain ⟨op0, h0, rfl⟩ := List.mem_map.1 hop
    obtain ⟨y, rfl⟩ := fills_imm h0
    exact reads_ren_imm _ y
  · -- es
    intro k b' hb' r hr
    obtain ⟨ent, hent, p, c, hp, hc, hck, hrn, b, hb, hfin⟩ := softEnt k r hr
    have hk : k ≠ 0 := by have := X.lab k b hb; omega
    obtain ⟨b1, h1, rfl⟩ := X.midBlk hk hb'
    rw [hb] at h1
    cases h1
    obtain ⟨e, he, ho, hn, hs⟩ := X.stepEnt ent hent
    rw [hp] at hs
    rcases X.stepCover he (by rw [hn]; exact hrn) with h | h
    · refine Or.inr ⟨p.o, by show renFin _ b.fin = _; rw [hfin]; rfl, ?_⟩
      have := step_ops he h
      rw [hs] at this
      rw [X.dstsPn]
      exact this
    · refine Or.inl ?_
      rw [X.dstsFQ, ← hck, newQ_some X.hinj hc]
      exact step_req he (by rw [hs]; rfl) h
  · -- esf
    intro k b' hb' hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨ent, hent, p, c, hp, hc, hck, hrn, b, hb, hfin⟩ := softEnt k r hr
    have hk : k ≠ 0 := by have := X.lab k b hb; omega
    obtain ⟨b1, h1, rfl⟩ := X.midBlk hk hb'
    rw [hb] at h1
    cases h1
    show finRegs (renFin _ b.fin) = []
    rw [hfin]
    rfl
  · -- rd
    intro k
    by_cases hk : k = 0
    · show RdP _ ((coP St k).map _)
      rw [hk, X.front0]
      trivial
    · refine RdP.ren _ (fun x hx => ?_) (X.fold.rdP k)
      rcases hx with hx | ⟨hm, hx⟩ | hx
      · rw [X.fix (Or.inr (X.gfr x hx).1)]
        exact Or.inl hx
      · rw [X.fixD (mem_coD_ops hx)]
        exact Or.inr ⟨hk, Or.inl ⟨hm, hx⟩⟩
      · have hx' := hx
        obtain ⟨st, -, p, c, -, -, -, hd⟩ := hx'
        rw [X.fixD (mem_coD_ops hd)]
        exact Or.inr (bondRd k x hk hx)
  · -- blk
    intro k r hr
    rw [X.dstsPn] at hr
    obtain ⟨e, he, hk, -⟩ := ops_step hr
    have := X.stepBlk he
    rw [hk] at this
    exact X.midSome this
  · -- sure
    intro r hr
    obtain ⟨e, he, ho, hn, hs⟩ := X.stepSure
    rw [X.dstsPn, ← ho]
    exact X.plainCover he hs (by rw [hn]; exact hr)
  · -- cent
    intro r hr
    exact hr.1 rfl
  · -- cedge
    intro x b' j _ hb' hj r hr
    exact X.cEdge hb' hj hr
  · -- cdef
    rintro x r ⟨-, ⟨-, hr⟩ | ⟨c, -, hr⟩⟩
    · exact ⟨_, by rw [X.dstsPn]; exact hr⟩
    · exact ⟨_, by rw [X.dstsPn]; exact hr⟩

/-- **The facts of the lists for `once`.** -/
theorem CoCtx.onceF (X : CoCtx nex s1 s3 nedF g2 St) :
    CoOnce (midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft)) (flattenNeed nedF) (coPn s1 St)
      (coPc nex s1 St) := by
  have cnt1 : ∀ {a : Nat} {l : List Nat}, a ∈ l → 1 ≤ List.count a l := fun h => List.count_pos_iff.2 h
  refine ⟨X.gnd, ?_, ?_, ?_, ?_⟩
  · -- newg
    intro r hr k hin
    have h1 := X.gfr r hr
    rcases X.frontClass hin with h | h
    · have := X.needLt r h
      omega
    · omega
  · -- one
    intro k
    rw [dsts_append, X.dstsPn, X.dstsFQ, List.nodup_iff_count]
    intro a
    rw [List.count_append]
    rcases X.newQ_eq k with ⟨x, c, -, -, e⟩ | e
    · rw [e]
      exact Nat.le_trans (coD_ops_req St k x a) (X.dOne a)
    · rw [e]
      have h0 := coD_ops_req St k 0 a
      have h1 := X.dOne a
      have h2 : List.count a (reqRegs ([] : List (Nat × Need × Nat × Nat))) = 0 := rfl
      omega
  · -- apart
    intro k k' hkk r hr hr'
    have d1 := X.dOne r
    rcases X.mem_front.1 hr with h | h
    · rcases X.mem_front.1 hr' with h' | h'
      · have := coD_ops_ops St hkk r
        have := cnt1 h
        have := cnt1 h'
        omega
      · rcases X.newQ_eq k' with ⟨x', c', -, -, e'⟩ | e'
        · rw [e'] at h'
          have := coD_ops_req St k x' r
          have := cnt1 h
          have := cnt1 h'
          omega
        · rw [e'] at h'
          cases h'
    · rcases X.newQ_eq k with ⟨x, c, hx, hck, e⟩ | e
      · rw [e] at h
        rcases X.mem_front.1 hr' with h' | h'
        · have := coD_ops_req St k' x r
          have := cnt1 h
          have := cnt1 h'
          omega
        · rcases X.newQ_eq k' with ⟨x', c', hx', hck', e'⟩ | e'
          · rw [e'] at h'
            have hxx : x ≠ x' := fun exx => by
              rw [exx, hx'] at hx
              cases hx
              exact hkk (hck.symm.trans hck')
            have := coD_req_req St hxx r
            have := cnt1 h
            have := cnt1 h'
            omega
          · rw [e'] at h'
            cases h'
      · rw [e] at h
        cases h
  · -- oldn
    intro k b' hk hb' r hr
    obtain ⟨b1, h1, rfl⟩ := X.midBlk hk hb'
    have key : r < s1.g.re ∧ r ∉ needRegs nex := by
      have ofDef : ∀ x, x ∈ blockDefs b1 → unproxy s1.g.cond x < s1.g.re ∧ unproxy s1.g.cond x ∉ needRegs nex := by
        intro x hx
        rw [unproxy_none (X.hP.proxy.1 k b1 h1 x hx)]
        exact ⟨X.hP.regs.1 k b1 h1 x (List.mem_append_right _ hx), fun hn => X.hP.nodef x hn k b1 h1 hx⟩
      rcases List.mem_append.1 hr with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact ofDef x (List.mem_append_left _ hx)
      · rcases List.mem_append.1 h with h | h
        · have h' : r ∈ dsts (b1.body.map (renPole (unproxy s1.g.cond))) := by
            have e : (coPc nex s1 St k).M = b1.body.map (renPole (unproxy s1.g.cond)) := by
              simp [coPc, h1]
            rw [← e]
            exact h
          rw [dsts_ren] at h'
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h'
          exact ofDef x (List.mem_append_right _ hx)
        · have h' : r ∈ dsts ((fillsOf s1.soft k).map (renPole (unproxy s1.g.cond))) := h
          rw [dsts_ren] at h'
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
          obtain ⟨x, c, q, hx, -, hq, hyq⟩ := mem_dsts_fillsOf hy
          rw [unproxy_none (X.nprox x c hx q hq y hyq)]
          refine ⟨(X.hP.qreg x c hx q hq).2 y hyq, fun hn => X.hP.nreq y hn k ?_⟩
          show y ∈ dsts (reqOps s1.soft k)
          rw [reqOps_split, dsts_append]
          exact List.mem_append_right _ hy
    refine ⟨fun hg => ?_, fun k' hin => ?_⟩
    · have := (X.gfr r hg).1
      omega
    · rcases X.frontClass hin with h | h
      · exact key.2 h
      · have := X.re2
        omega

/-- **The clause `view` of `MidN` behind `+coerce-lazy`.** -/
theorem CoCtx.view (X : CoCtx nex s1 s3 nedF g2 St) :
    GInv (fun _ => False) (midView s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft)) 0 :=
  gInv_coDec X.dec X.onceF X.hP.view

end Formalization.SkaModel.Total
