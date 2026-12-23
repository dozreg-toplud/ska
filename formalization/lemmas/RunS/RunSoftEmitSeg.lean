import lemmas.RunS.RunSoftEmitNoTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The closed code of a soft call with tries: the store of its segment (Fable 5.2, 2026-12-17, track RN1)

Item B of the plan, debt D23, twenty-third run.  The closed code of `+soft-emit` runs, between the head of a
call and the block of its bond, the cuts, the moves, and one try per cell handed on (`+soft-try`, all or
nothing).  This file has what these do to the store, with no code in it but the moves:

1. `runSoft_sim_le`: the simulation principle in the form the composition needs: a relation on points (state,
   store, trace, jump) of the two runs, and the closed side given by an equation of runs (the laws of the
   tries are equations, not flows).
2. `soft_moves`: the moves of every part handed on (`topMove`).
3. `flagSem_tries`: the tries of `flag` are `fillTries` of the tries with their nouns, and the last flag is 0
   exactly when every noun fits.
4. `closedFill` (the moves, then the tries) and `closedFill_fit`: where every part handed on fits, it is
   `topsFill`, the store that `RunS` enters the block of the bond with (`softFill_fitS`).
5. `hardCuts_tops_nodup`: the parts handed on name registers apart. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The simulation principle with a relation on points -/

/-- A point of a run: the state, the store, the trace and the jump. -/
abbrev Pt (σ : Type) := σ × Regs × Trace × Jmp

/-- Two outcomes of blocks: two results related by `E`, or two points related by `P`. -/
def BRelP (E : Tone × σ → Tone × σ → Prop) (P : Pt σ → Pt σ → Prop) : BOut σ → BOut σ → Prop
  | .inl r, .inl r' => E r r'
  | .inr p, .inr q => P p q
  | _, _ => False

/-- **The simulation principle, one direction, with a relation on points.**  At every pair of related points
from the first of which the code `bl` gives a result: `bl` reaches an outcome through its block and more
blocks, the run of `bl'` from the second point is the run from an outcome, and the two outcomes are related.
Then a result of `bl` is a result of `bl'`, up to `E`. -/
theorem runSoft_sim_le {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (E : Tone × σ → Tone × σ → Prop) (P : Pt σ → Pt σ → Prop)
    (hstep : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (q : Pt σ) (r : Tone × σ), P (st, m, tr, j) q →
      runSoft O bl X rq scry st m tr j = some r →
      ∃ b x x2 y,
        HoonMap.get bl j.there = some b ∧ stepX O scry X b (rq.filter (·.o == j.there)) st m tr j = some x ∧
        Flow O scry bl X rq x x2 ∧
        runSoft O bl' X' rq' scry q.1 q.2.1 q.2.2.1 q.2.2.2 = runCont (runSoft O bl' X' rq' scry) y ∧
        BRelP E P x2 y) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r → ∀ q, P (st, m, tr, j) q →
        ∃ r', runSoft O bl' X' rq' scry q.1 q.2.1 q.2.2.1 q.2.2.2 = some r' ∧ E r r' := by
  apply runSoft_induct_flow
  intro st m tr j r hrun H q hP
  obtain ⟨b, x, x2, y, hb, hx, hf, hr', hrel⟩ := hstep st m tr j q r hP hrun
  have h := H b x x2 hb hx hf
  rw [hr']
  cases x2 with
  | inl r2 =>
    cases y with
    | inl r' =>
      have e : r2 = r := h
      exact ⟨r', rfl, by rw [← e]; exact hrel⟩
    | inr q' => exact hrel.elim
  | inr p =>
    cases y with
    | inl r' => exact hrel.elim
    | inr q' =>
      obtain ⟨st1, m1, tr1, j1⟩ := p
      obtain ⟨st1', m1', tr1', j1'⟩ := q'
      exact h (st1', m1', tr1', j1') hrel

/-! ## 2. The moves -/

/-- The register that receives a part handed on whole: of a `%this` and of a `%both`. -/
def headReg : Need → Option Nat
  | Need.this d => some d
  | Need.both d _ _ => some d
  | _ => Option.none

/-- What the moves do for one part handed on: its register receives the noun. -/
def topMove (t : Nat × Noun × Need) (m : Regs) : Regs :=
  match headReg t.2.2 with
  | some d => HoonMap.put m d (some t.2.1)
  | Option.none => m

theorem headReg_mem {n : Need} {d : Nat} (h : headReg n = some d) : d ∈ flattenNeed n := by
  cases n <;> simp [headReg] at h <;> subst h <;> simp [flattenNeed]

theorem softMoves_cons (q r : Nat) (ned : Need) (l : List (Nat × Nat × Need)) :
    softMoves ((q, r, ned) :: l) = (match headReg ned with
      | some d => if r = d then [] else [Pole.mov r d]
      | Option.none => []) ++ softMoves l := by
  cases ned with
  | none => rfl
  | this d => by_cases h : r = d <;> simp [softMoves, List.filterMap_cons, headReg, h]
  | pair _ _ => rfl
  | both d _ _ => by_cases h : r = d <;> simp [softMoves, List.filterMap_cons, headReg, h]
  | lax _ _ _ _ => rfl

theorem topMove_loc (t : Nat × Noun × Need) : Loc (fun x => headReg t.2.2 = some x) (topMove t) := by
  unfold topMove
  cases hh : headReg t.2.2 with
  | none => exact ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | some d =>
    constructor
    · intro m x hx
      show HoonMap.get (HoonMap.put m d _) x = _
      rw [HoonMap.get_put, if_neg (fun e => hx (by rw [e]))]
    · intro m m' x h
      show HoonMap.get (HoonMap.put m d _) x = HoonMap.get (HoonMap.put m' d _) x
      rw [HoonMap.get_put, HoonMap.get_put, h]

theorem moves_loc : ∀ (l : List (Nat × Noun × Need)),
    Loc (fun x => ∃ t ∈ l, headReg t.2.2 = some x) (fun m => l.foldl (fun m t => topMove t m) m)
  | [] => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | t :: l => by
    have h1 : Loc (fun x => ∃ t' ∈ t :: l, headReg t'.2.2 = some x) (topMove t) :=
      (topMove_loc t).mono (fun x hx => ⟨t, List.mem_cons.2 (Or.inl rfl), hx⟩)
    have h2 : Loc (fun x => ∃ t' ∈ t :: l, headReg t'.2.2 = some x) (fun m => l.foldl (fun m t => topMove t m) m) :=
      (moves_loc l).mono (fun x ⟨t', ht', hx⟩ => ⟨t', List.mem_cons_of_mem _ ht', hx⟩)
    exact h1.comp h2

/-- **The moves of `+soft-emit`** (Hoon line 5338), for every part handed on: the register of a `%this` and of
a `%both` receives its noun (`topMove`); no other register changes. -/
theorem soft_moves (u : Nat → Nat) (N : Nat) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace)
    (reqs : List (Nat × Need × Nat × Nat)) :
    ∀ (tops : List (Nat × Nat × Need)) (ctops : List (Nat × Noun × Need)) (m mm : Regs),
      All2 (TopsOK u N reqs m) tops ctops →
      (∀ t ∈ tops, ∀ d, headReg t.2.2 = some d → u d = d) →
      (∀ t ∈ tops, ∀ t' ∈ tops, ∀ d, headReg t'.2.2 = some d → u t.2.1 ≠ d) →
      ∃ m', runOps O scry st m tr ((softMoves tops).map (renPole u)) = some (Tone.zero (A 0), m', tr, st) ∧
        (∀ y, (∀ t ∈ tops, headReg t.2.2 ≠ some y) → HoonMap.get m' y = HoonMap.get m y) ∧
        ∀ (D : Nat → Prop), (∀ y, D y → HoonMap.get m y = HoonMap.get mm y) →
          ∀ y, D y → HoonMap.get m' y = HoonMap.get (ctops.foldl (fun m t => topMove t m) mm) y := by
  intro tops
  induction tops with
  | nil =>
    intro ctops m mm h _ _
    cases h
    exact ⟨m, rfl, fun _ _ => rfl, fun _ h => h⟩
  | cons a l ih =>
    intro ctops m mm h hD hS
    cases h with
    | @cons _ b _ l' hab hl =>
    obtain ⟨nd, r, ned⟩ := a
    obtain ⟨t1, t2, t3, _⟩ := hab
    have t2' : ned = b.2.2 := t2
    have hmem : (nd, r, ned) ∈ (nd, r, ned) :: l := List.mem_cons.2 (Or.inl rfl)
    cases hh : headReg ned with
    | none =>
      obtain ⟨m', hr, hfr, hf⟩ := ih l' m mm hl (fun t ht => hD t (List.mem_cons_of_mem _ ht))
        (fun t ht t' ht' => hS t (List.mem_cons_of_mem _ ht) t' (List.mem_cons_of_mem _ ht'))
      refine ⟨m', ?_, fun y hy => hfr y (fun t ht => hy t (List.mem_cons_of_mem _ ht)), fun D hag y hy => ?_⟩
      · rw [softMoves_cons, hh]; exact hr
      · have e : topMove b mm = mm := by unfold topMove; rw [← t2', hh]
        show HoonMap.get m' y = HoonMap.get (l'.foldl (fun m t => topMove t m) (topMove b mm)) y
        rw [e]; exact hf D hag y hy
    | some d =>
      have hud : u d = d := hD _ hmem d hh
      have hrd : u r ≠ d := hS _ hmem _ hmem d hh
      have hne : r ≠ d := fun e => hrd (by rw [e]; exact hud)
      have hl' : All2 (TopsOK u N reqs (HoonMap.put m d (some b.2.1))) l l' := by
        refine hl.imp_mem (fun a' ha' b' hab' => ?_)
        obtain ⟨s1, s2, s3, s4⟩ := hab'
        refine ⟨s1, s2, ?_, s4⟩
        have hx : u a'.2.1 ≠ d := hS _ (List.mem_cons_of_mem _ ha') _ hmem d hh
        rw [← s3]
        exact read_congr (by rw [HoonMap.get_put, if_neg hx])
      obtain ⟨m', hr, hfr, hf⟩ := ih l' (HoonMap.put m d (some b.2.1)) (HoonMap.put mm d (some b.2.1)) hl'
        (fun t ht => hD t (List.mem_cons_of_mem _ ht))
        (fun t ht t' ht' => hS t (List.mem_cons_of_mem _ ht) t' (List.mem_cons_of_mem _ ht'))
      refine ⟨m', ?_, fun y hy => ?_, fun D hag y hy => ?_⟩
      · rw [softMoves_cons, hh]
        show runOps O scry st m tr (List.map (renPole u) ((if r = d then [] else [Pole.mov r d]) ++ softMoves l)) = _
        rw [if_neg hne]
        show runOps O scry st m tr (Pole.mov (u r) (u d) :: _) = _
        rw [hud, runOps_mov_cons O scry st tr (u r) d _ m (some b.2.1) (get_of_read t3)]
        exact hr
      · rw [hfr y (fun t ht => hy t (List.mem_cons_of_mem _ ht)), HoonMap.get_put,
          if_neg (fun e => hy _ hmem (by rw [e]; exact hh))]
      · have e : topMove b mm = HoonMap.put mm d (some b.2.1) := by unfold topMove; rw [← t2', hh]
        show HoonMap.get m' y = HoonMap.get (l'.foldl (fun m t => topMove t m) (topMove b mm)) y
        rw [e]
        refine hf D (fun y hy => ?_) y hy
        rw [HoonMap.get_put, HoonMap.get_put, hag y hy]

/-! ## 3. The tries of `flag` -/

/-- **The tries of `flag` are `fillTries` of the tries with their nouns**, outside the flags; and the last flag
holds what `f0` held when every noun fits its need, and 1 when one does not.  `L` is in the order of
`softFlagLoop` (its head runs last), `LV` has the nouns. -/
theorem flagSem_tries (u : Nat → Nat) (f0 : Nat) (v0 : Noun) (hu0 : u f0 = f0) :
    ∀ (L : List (Nat × Nat × Need)) (LV : List (Nat × Noun × Need)) (F : List Nat) (m : Regs),
      All2 (fun t c => t.2.2 = c.2.2 ∧ read (u t.2.1) m = some c.2.1) L LV → L.length = F.length →
      read f0 m = some v0 → (∀ fl ∈ F, u fl = fl) → f0 ∉ F →
      (∀ t ∈ L, u t.2.1 ∉ F ∧ ∀ t' ∈ L, u t.2.1 ∉ flattenNeed t'.2.2) →
      (∀ t ∈ L, f0 ∉ flattenNeed t.2.2 ∧ ∀ fl ∈ F, fl ∉ flattenNeed t.2.2) →
      ∃ mE, flagSem u f0 L F m = some mE ∧
        (∀ y, y ∉ F → HoonMap.get mE y = HoonMap.get (fillTries LV.reverse m) y) ∧
        read (F.headD f0) mE = some (if LV.all (fun c => fits c.2.2 c.2.1) = true then v0 else A 1) := by
  intro L
  induction L with
  | nil =>
    intro LV F m h hlen h0 _ _ _ _
    cases h
    cases F with
    | nil => exact ⟨m, rfl, fun _ _ => rfl, by simpa using h0⟩
    | cons _ _ => cases hlen
  | cons t L ih =>
    intro LV F m h hlen h0 huF hf0 hsrc hned
    cases h with
    | @cons _ c _ LV' hab hl =>
    cases F with
    | nil => cases hlen
    | cons fl F' =>
    obtain ⟨q, r, ned⟩ := t
    have hmem : (q, r, ned) ∈ (q, r, ned) :: L := List.mem_cons.2 (Or.inl rfl)
    obtain ⟨m1, e1, a1, r1⟩ := ih LV' F' m hl (by simpa using hlen) h0
      (fun x hx => huF x (List.mem_cons_of_mem _ hx)) (fun hx => hf0 (List.mem_cons_of_mem _ hx))
      (fun t ht => ⟨fun hx => (hsrc t (List.mem_cons_of_mem _ ht)).1 (List.mem_cons_of_mem _ hx),
        fun t' ht' => (hsrc t (List.mem_cons_of_mem _ ht)).2 t' (List.mem_cons_of_mem _ ht')⟩)
      (fun t ht => ⟨(hned t (List.mem_cons_of_mem _ ht)).1,
        fun x hx => (hned t (List.mem_cons_of_mem _ ht)).2 x (List.mem_cons_of_mem _ hx)⟩)
    obtain ⟨hn2, hx0⟩ := hab
    have hn2' : ned = c.2.2 := hn2
    have hx0' : read (u r) m = some c.2.1 := hx0
    -- the source still holds its noun
    have hx : read (u r) m1 = some c.2.1 := by
      rw [← hx0']
      refine read_congr ?_
      rw [a1 (u r) (fun hx => (hsrc _ hmem).1 (List.mem_cons_of_mem _ hx))]
      refine (fillTries_loc LV'.reverse).out m (u r) ?_
      rintro ⟨c', hc', hin⟩
      obtain ⟨t', ht', e'⟩ := hl.mem_right c' (List.mem_reverse.1 hc')
      exact (hsrc _ hmem).2 t' (List.mem_cons_of_mem _ ht') (by rw [e'.1]; exact hin)
    have hstep : ∀ y, y ∉ fl :: F' → HoonMap.get (tryStep c m1) y =
        HoonMap.get (fillTries (c :: LV').reverse m) y := by
      intro y hy
      rw [List.reverse_cons, fillTries_append, fillTries_one]
      exact (tryStep_loc c).loc m1 _ y (a1 y (fun h => hy (List.mem_cons_of_mem _ h)))
    have hflN : ∀ M : Regs, ∀ y, y ∉ fl :: F' → ∀ v, HoonMap.get (HoonMap.put M fl v) y = HoonMap.get M y := by
      intro M y hy v
      rw [HoonMap.get_put, if_neg (fun e => hy (by rw [e]; exact List.mem_cons.2 (Or.inl rfl)))]
    have hfu : u (F'.headD f0) = F'.headD f0 := by
      cases F' with
      | nil => exact hu0
      | cons f1 _ => exact huF f1 (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl rfl)))
    simp only [flagSem, e1, Option.bind_some, hx]
    by_cases hfit : fits ned c.2.1 = true
    · have hsome : (fillNeed whole ned c.2.1 m1).isSome = true := by rw [fillNeed_isSome]; exact hfit
      obtain ⟨mF, hmF⟩ := Option.isSome_iff_exists.1 hsome
      have hts : tryStep c m1 = mF := by unfold tryStep; rw [← hn2', hmF]
      rw [if_pos hfit, hfu, r1, hmF]
      refine ⟨_, rfl, fun y hy => ?_, ?_⟩
      · rw [hflN mF y hy, ← hts]; exact hstep y hy
      · show read fl (HoonMap.put mF fl _) = _
        have : (List.all (c :: LV') fun c => fits c.2.2 c.2.1) = (LV'.all fun c => fits c.2.2 c.2.1) := by
          rw [List.all_cons, ← hn2', hfit, Bool.true_and]
        rw [this]
        simp [read, HoonMap.get_put]
    · have hnone : fillNeed whole ned c.2.1 m1 = none := by
        have := fillNeed_isSome whole ned c.2.1 m1
        cases hq : fillNeed whole ned c.2.1 m1 with
        | none => rfl
        | some _ => rw [hq] at this; exact absurd this.symm hfit
      have hts : tryStep c m1 = rests (fun _ => A 0) (flattenNeed ned) m1 := by
        unfold tryStep; rw [← hn2', hnone]
      rw [if_neg hfit]
      refine ⟨_, rfl, fun y hy => ?_, ?_⟩
      · rw [hflN _ y hy, ← hts]; exact hstep y hy
      · show read fl (HoonMap.put _ fl _) = _
        have : (List.all (c :: LV') fun c => fits c.2.2 c.2.1) = false := by
          rw [List.all_cons, ← hn2']
          simp [hfit]
        rw [this]
        simp [read, HoonMap.get_put]

/-! ## 4. The store of the closed code where every part handed on fits -/

/-- The try of a part handed on: of a pair, and of a `%both` as its pair (`tries` of `+soft-emit`). -/
def topTry (t : Nat × Noun × Need) : Option (Nat × Noun × Need) :=
  match t.2.2 with
  | Need.pair h t' => some (t.1, t.2.1, Need.pair h t')
  | Need.both _ h t' => some (t.1, t.2.1, Need.pair h t')
  | _ => Option.none

/-- **The store of the closed code after the moves and the tries**: every register of a `%this` and a `%both`
handed on receives its noun, then each cell handed on is tried all or nothing, in order. -/
def closedFill (ctops : List (Nat × Noun × Need)) (m : Regs) : Regs :=
  fillTries (ctops.filterMap topTry) (ctops.foldl (fun m t => topMove t m) m)

theorem topTry_sub {t t0 : Nat × Noun × Need} (h : topTry t = some t0) :
    ∀ x ∈ flattenNeed t0.2.2, x ∈ flattenNeed t.2.2 := by
  unfold topTry at h
  split at h
  · rename_i hh tt e; cases h; intro x hx; rw [e]; exact hx
  · rename_i d hh tt e; cases h; intro x hx; rw [e]
    simp only [flattenNeed, List.mem_cons]; exact Or.inr hx
  · cases h

/-- One part handed on that fits: filling its need whole is its move, then its try. -/
theorem topStep_fit (t : Nat × Noun × Need) (m : Regs) (hf : fits t.2.2 t.2.1 = true) (hn : TopNeed t.2.2) :
    (fillNeed whole t.2.2 t.2.1 m).getD m = fillTries (topTry t).toList (topMove t m) := by
  obtain ⟨nd, v, ned⟩ := t
  have hsome : (fillNeed whole ned v m).isSome = true := by rw [fillNeed_isSome]; exact hf
  rcases hn with ⟨d, hd⟩ | ⟨h, t', hd⟩ | ⟨d, h, t', hd⟩
  · have hd' : ned = Need.this d := hd
    subst hd'
    cases v <;> rfl
  · have hd' : ned = Need.pair h t' := hd
    subst hd'
    obtain ⟨mF, hmF⟩ := Option.isSome_iff_exists.1 hsome
    show (fillNeed whole (Need.pair h t') v m).getD m = tryStep (nd, v, Need.pair h t') m
    unfold tryStep
    simp only [hmF, Option.getD_some]
  · have hd' : ned = Need.both d h t' := hd
    subst hd'
    cases v with
    | atom n => simp [fits] at hf
    | cell a b =>
      obtain ⟨mF, hmF⟩ := Option.isSome_iff_exists.1 hsome
      have hmF' : fillNeed whole (Need.pair h t') (Noun.cell a b) (HoonMap.put m d (some (Noun.cell a b))) = some mF :=
        hmF
      show (fillNeed whole (Need.both d h t') (Noun.cell a b) m).getD m =
        tryStep (nd, Noun.cell a b, Need.pair h t') (HoonMap.put m d (some (Noun.cell a b)))
      unfold tryStep
      simp only [hmF, hmF', Option.getD_some]

/-- **Where every part handed on fits, the closed code has the store of `topsFill`**: the moves all come before
the tries, and the registers of two parts are apart, so the order plays no part. -/
theorem closedFill_fit : ∀ (ctops : List (Nat × Noun × Need)) (m : Regs),
    (∀ t ∈ ctops, fits t.2.2 t.2.1 = true ∧ TopNeed t.2.2) →
    (ctops.flatMap fun t => flattenNeed t.2.2).Nodup →
    ∀ y, HoonMap.get (closedFill ctops m) y = HoonMap.get (topsFill ctops m) y
  | [], _, _, _, _ => rfl
  | t :: l, m, hall, hnd, y => by
    rw [List.flatMap_cons] at hnd
    obtain ⟨_, n2, n3⟩ := List.nodup_append.1 hnd
    obtain ⟨hf, hn⟩ := hall t (List.mem_cons.2 (Or.inl rfl))
    have ih := closedFill_fit l (fillTries (topTry t).toList (topMove t m))
      (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht')) n2 y
    have e1 : topsFill (t :: l) m = topsFill l (fillTries (topTry t).toList (topMove t m)) := by
      show List.foldl _ ((fillNeed whole t.2.2 t.2.1 m).getD m) l = _
      rw [topStep_fit t m hf hn]; rfl
    have e2 : closedFill (t :: l) m = fillTries (l.filterMap topTry)
        (fillTries (topTry t).toList (l.foldl (fun m t => topMove t m) (topMove t m))) := by
      unfold closedFill
      rw [List.filterMap_cons]
      cases topTry t with
      | none => rfl
      | some t0 => exact fillTries_cons _ _ _
    rw [e1, ← ih, e2]
    unfold closedFill
    refine Loc.ctx (fillTries_loc (l.filterMap topTry)) (fun x => ?_) y
    refine Loc.swap (moves_loc l) (fillTries_loc (topTry t).toList) ?_ (topMove t m) x
    rintro z ⟨t', ht', hz⟩ ⟨t0, ht0, hz0⟩
    have ht0' : topTry t = some t0 := by
      cases hq : topTry t with
      | none => rw [hq] at ht0; cases ht0
      | some t1 => rw [hq] at ht0; simp at ht0; rw [ht0]
    exact n3 z (topTry_sub ht0' z hz0) z (List.mem_flatMap.2 ⟨t', ht', headReg_mem hz⟩) rfl

/-! ## 5. The parts handed on name registers apart -/

/-- The registers of the parts that a cut hands on are a sublist of the registers of the need. -/
theorem hardCut_tops_sub (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (H : HCut),
    hardCut sur k ned v node pre = some H → (H.tops.flatMap fun t => flattenNeed t.2.2).Sublist (flattenNeed ned)
  | Need.none, v, node, pre, H, h => by
    simp only [hardCut, Option.some.injEq] at h; subst h; exact List.Sublist.refl _
  | Need.lax _ _ _ _, v, node, pre, H, h => by
    simp only [hardCut, Option.some.injEq] at h; subst h; exact List.nil_sublist _
  | Need.this r, v, node, pre, H, h => by
    simp only [hardCut] at h
    split at h
    · cases h; simp [flattenNeed]
    · cases h; exact List.nil_sublist _
  | Need.pair hh tt, v, node, pre, H, h => by
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h; simp
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h; simp
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        show ((X.tops ++ Y.tops).flatMap _).Sublist (flattenNeed hh ++ flattenNeed tt)
        rw [List.flatMap_append]
        exact (hardCut_tops_sub sur k hh a _ _ X hX).append (hardCut_tops_sub sur k tt b _ _ Y hY)
  | Need.both d hh tt, v, node, pre, H, h => by
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h; simp
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h; simp
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        show ((X.tops ++ Y.tops).flatMap _).Sublist (d :: (flattenNeed hh ++ flattenNeed tt))
        rw [List.flatMap_append]
        exact List.Sublist.cons _
          ((hardCut_tops_sub sur k hh a _ _ X hX).append (hardCut_tops_sub sur k tt b _ _ Y hY))

/-- **The parts handed on by the cuts of the requests name registers apart**, where no register is twice in
the needs of the requests. -/
theorem hardCuts_tops_nodup (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (H : HCut), hardCuts sur k og V reqs = some H →
      (H.tops.flatMap fun t => flattenNeed t.2.2).Sublist (reqs.flatMap fun q => flattenNeed q.2.1)
  | [], H, h => by
    simp only [hardCuts, Option.some.injEq] at h; subst h; exact List.Sublist.refl _
  | q :: rest, H, h => by
    simp only [hardCuts] at h
    obtain ⟨X, hX, h⟩ := optB_some h
    obtain ⟨Y, hY, h⟩ := optM_some h
    subst h
    show ((X.tops ++ Y.tops).flatMap _).Sublist _
    rw [List.flatMap_append, List.flatMap_cons]
    exact (hardCut_tops_sub sur k _ _ _ _ X hX).append (hardCuts_tops_nodup sur k og V rest Y hY)

end Formalization.SkaModel.RunSpec
