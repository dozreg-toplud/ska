import lemmas.Run.RunSoft
import lemmas.Compiler.TreapList

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `Run` on a state with no open soft call, block by block (track RN1, 2026-12-10)

Plumbing for the proofs about `Run` (`lemmas/Run/Run.lean`); no statement about an arm of the compiler here.

1. `get_mapVals`, `get_unpM`: the open code `unpM g` holds at a label the block of `g`, its proxies read through
   `cond`.
2. `Run_softFree`: with no soft call open, `Run` is `runFrom` on the open code under the requests given and those
   of the other frames (`softRecord` records nothing, `+soft-done` emits nothing).
3. `blockStep`: one block of `runFrom` (parameters, requests, body, terminator), as an outcome or the next jump;
   `runFrom_eq` (the unfolding of `runFrom` through it), `runFrom_induct` (induction on a run that returns),
   `blockStep_target` (the next jump is a target of the terminator).
4. `runFrom_frame`: two codes that agree on a set of labels closed under the jumps of the first, and two request
   lists that do the same to every store at every label of the set, give the same run from a label of the set.
   `runFrom_hop`: the same for a run that enters through an empty hop block of the first code.

Imports an old proof file, `lemmas/Compiler/TreapList.lean` (`TreapMap.mem_tap`, `TreapMap.ext`), which builds on
this track. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. Maps -/

section maps
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {ν μ : Type}

theorem get_foldl_mapStep (u : ν → μ) (m : Map ν) (k : Nat) :
    ∀ (L : List Nat) (acc : Map μ), HoonMap.get (L.foldl (mapStep u m) acc) k =
      if k ∈ L then (match HoonMap.get m k with | some b => some (u b) | none => HoonMap.get acc k)
      else HoonMap.get acc k
  | [], acc => by simp
  | a :: L, acc => by
    rw [List.foldl_cons, get_foldl_mapStep u m k L]
    by_cases hka : k = a
    · subst hka
      cases hm : HoonMap.get m k with
      | none => simp [mapStep, hm]
      | some b => simp [mapStep, hm, HoonMap.get_put]
    · cases hm : HoonMap.get m a with
      | none => simp [mapStep, hm, hka]
      | some b => simp [mapStep, hm, hka, HoonMap.get_put]

/-- `mapVals` maps the value at every key. -/
theorem get_mapVals (u : ν → μ) (m : Map ν) (k : Nat) :
    HoonMap.get (mapVals u m) k = (HoonMap.get m k).map u := by
  unfold mapVals
  rw [get_foldl_mapStep]
  cases hm : HoonMap.get m k with
  | none =>
    have hk : k ∉ HoonMapKeys.keys m := by rw [HoonMapKeys.mem_keys, hm]; simp
    simp [hk, HoonMap.get_empty]
  | some b =>
    have hk : k ∈ HoonMapKeys.keys m := by rw [HoonMapKeys.mem_keys, hm]; rfl
    simp [hk]

end maps

/-- The open code at a label: the block of the state, every proxy read as its definition. -/
theorem get_unpM (g : Comp.Gen TM) (o : Nat) :
    HoonMap.get (unpM g) o = (HoonMap.get g.blocks o).map (renBlob (unproxy g.cond)) :=
  get_mapVals _ _ _

/-! ## 2. `Run` with no soft call open -/

theorem get_soft_of_softFree {s : GenSf TM} (h : softFree s = true) (o : Nat) : HoonMap.get s.soft o = none := by
  cases hg : HoonMap.get s.soft o with
  | none => rfl
  | some c =>
    have hm : (o, c) ∈ TreapMap.tap s.soft := (TreapMap.mem_tap s.soft o c).2 hg
    unfold softFree at h
    cases ht : TreapMap.tap s.soft with
    | nil => rw [ht] at hm; cases hm
    | cons a l => rw [ht] at h; cases h

/-- No soft label is alive in the state. -/
def NoLabel (s : GenSf TM) : Prop := ∀ o, HoonMap.get s.sofp o = none

theorem softRecord_noSoft (s : GenSf TM) (h : NoLabel s) :
    ∀ (l : List Req) (store : Regs) (acc : List Req),
      softRecord l s store acc = some (s, acc.reverse ++ l, store)
  | [], store, acc => by simp [softRecord]
  | q :: rest, store, acc => by
    simp only [softRecord, h q.o, Option.isNone_none, if_true]
    rw [softRecord_noSoft s h rest store (q :: acc)]
    simp

theorem softDone_softFree (s : GenSf TM) (h : softFree s = true) :
    softDone softEmit TreapMap.tap s = some s.g := by
  have ht : TreapMap.tap s.soft = [] := by
    unfold softFree at h
    cases ht : TreapMap.tap s.soft with
    | nil => rfl
    | cons a l => rw [ht] at h; cases h
  unfold softDone
  rw [ht]
  split <;> rfl

/-- **With no soft call open, `Run` is the run of the open code** under the requests given, then those of the
other frames. -/
theorem Run_softFree (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (h : softFree s = true)
    (hl : NoLabel s) :
    Run (gul := gul) w s t rq = (runFrom w.O (unpM s.g) (rq ++ w.frames) gul w.st w.store w.trace t).map (·.1) := by
  unfold Run
  rw [softRecord_noSoft s hl]
  simp [softDone_softFree s h]

/-! ## 3. One block of `runFrom` -/

/-- The labels a terminator can jump to. -/
def finTargets : Termin → List Nat
  | Termin.lti _ _ z o => [z.there, o.there]
  | Termin.clq _ z o => [z.there, o.there]
  | Termin.eqq _ _ z o => [z.there, o.there]
  | Termin.brn _ z o => [z.there, o.there]
  | Termin.brz _ z o => [z.there, o.there]
  | Termin.hop t => [t.there]
  | _ => []

/-- The terminator of a block, after its body. -/
def finStep (O : Oracle σ) (scry : Noun) (fin : Termin) (st : σ) (regs : Regs) (trace : Trace) : Option (BOut σ) :=
  match fin with
  | Termin.lti n r z o => (read r regs).bind fun v =>
      some (.inr (st, regs, trace, if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o))
  | Termin.clq r z o => (read r regs).bind fun v =>
      some (.inr (st, regs, trace, match v with | Noun.cell _ _ => z | Noun.atom _ => o))
  | Termin.eqq l r z o => (read l regs).bind fun x => (read r regs).bind fun y =>
      some (.inr (st, regs, trace, if x = y then z else o))
  | Termin.brn r z o => (read r regs).bind fun v =>
      if v = A 0 then some (.inr (st, regs, trace, z))
      else if v = A 1 then some (.inr (st, regs, trace, o))
      else some (.inl (Tone.two trace, st))
  | Termin.brz r z o => (read r regs).bind fun v => some (.inr (st, regs, trace, if v = A 0 then z else o))
  | Termin.hop t => some (.inr (st, regs, trace, t))
  | Termin.jmp a v => (v.mapM (read · regs)).bind fun vs => (O.call st a false vs trace scry).map .inl
  | Termin.jmf a v _ => (v.mapM (read · regs)).bind fun vs => (O.call st a false vs trace scry).map .inl
  | Termin.jsp a r => (read r regs).bind fun v => (O.call st a true [v] trace scry).map .inl
  | Termin.jsf a r _ => (read r regs).bind fun v => (O.call st a true [v] trace scry).map .inl
  | Termin.don r => (read r regs).bind fun v => some (.inl (Tone.zero v, st))
  | Termin.bom _ => some (.inl (Tone.two trace, st))

/-- One block entered by the jump `j` under the requests `rqs` at it: the parameters, the requests, the body, the
terminator. -/
def blockStep (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (regs : Regs) (trace : Trace)
    (j : Jmp) : Option (BOut σ) :=
  (evalPass j.args b.par regs).bind fun regs1 =>
  match rqs.foldlM fillReq regs1 with
  | Option.none => some (.inl (Tone.two trace, st))
  | some regs2 =>
    (runOps O scry st regs2 trace b.body).bind fun x =>
      match x.1 with
      | Tone.zero _ => finStep O scry b.fin x.2.2.2 x.2.1 x.2.2.1
      | _ => some (.inl (x.1, x.2.2.2))

/-- After a block: the outcome, or the run `f` from the next jump. -/
def runCont (f : σ → Regs → Trace → Jmp → Option (Tone × σ)) : BOut σ → Option (Tone × σ)
  | .inl r => some r
  | .inr (st, regs, trace, j) => f st regs trace j

/-- The body of `runFrom` over a function `f` for its calls to itself (the text of `runFrom`). -/
def runBody (f : σ → Regs → Trace → Jmp → Option (Tone × σ)) (O : Oracle σ) (bl : TM Blob) (rq : List Req)
    (scry : Noun) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) : Option (Tone × σ) :=
  (HoonMap.get bl j.there) >>= fun b =>
  (evalPass j.args b.par regs) >>= fun regs1 =>
  match (rq.filter (·.o == j.there)).foldlM fillReq regs1 with
  | Option.none => some (Tone.two trace, st)
  | some regs2 =>
    (runOps O scry st regs2 trace b.body) >>= fun (ton, regs, trace, st) =>
      match ton with
      | Tone.zero _ =>
        (match b.fin with
        | Termin.lti n r z o => (read r regs) >>= fun v =>
            f st regs trace (if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o)
        | Termin.clq r z o => (read r regs) >>= fun v =>
            f st regs trace (match v with | Noun.cell _ _ => z | Noun.atom _ => o)
        | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
            f st regs trace (if x = y then z else o)
        | Termin.brn r z o => (read r regs) >>= fun v =>
            if v = A 0 then f st regs trace z
            else if v = A 1 then f st regs trace o
            else some (Tone.two trace, st)
        | Termin.brz r z o => (read r regs) >>= fun v =>
            f st regs trace (if v = A 0 then z else o)
        | Termin.hop t => f st regs trace t
        | Termin.jmp a v => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
        | Termin.jmf a v _ => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
        | Termin.jsp a r => (read r regs) >>= fun v => O.call st a true [v] trace scry
        | Termin.jsf a r _ => (read r regs) >>= fun v => O.call st a true [v] trace scry
        | Termin.don r => (read r regs) >>= fun v => some (Tone.zero v, st)
        | Termin.bom _ => some (Tone.two trace, st))
      | _ => some (ton, st)

theorem runBody_eq (f : σ → Regs → Trace → Jmp → Option (Tone × σ)) (O : Oracle σ) (bl : TM Blob) (rq : List Req)
    (scry : Noun) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) :
    runBody f O bl rq scry st regs trace j =
      (HoonMap.get bl j.there).bind fun b =>
        (blockStep O scry b (rq.filter (·.o == j.there)) st regs trace j).bind (runCont f) := by
  unfold runBody blockStep
  cases HoonMap.get bl j.there with
  | none => rfl
  | some b =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases evalPass j.args b.par regs with
    | none => rfl
    | some regs1 =>
      simp only [Option.bind_some]
      cases List.foldlM fillReq regs1 (rq.filter fun x => x.o == j.there) with
      | none => rfl
      | some regs2 =>
        simp only []
        cases runOps O scry st regs2 trace b.body with
        | none => rfl
        | some x =>
          obtain ⟨ton, regs', tr', st'⟩ := x
          simp only [Option.bind_some]
          cases ton with
          | zero p =>
            simp only []
            cases b.fin with
            | lti n r z o => simp only [finStep]; cases read r regs' <;> rfl
            | clq r z o => simp only [finStep]; cases read r regs' <;> rfl
            | eqq l r z o =>
              simp only [finStep]
              cases read l regs' with
              | none => rfl
              | some x => simp only [Option.bind_some]; cases read r regs' <;> rfl
            | brn r z o =>
              simp only [finStep]
              cases read r regs' with
              | none => rfl
              | some v =>
                simp only [Option.bind_some]
                by_cases h0 : v = A 0
                · simp only [h0, if_true]; rfl
                · by_cases h1 : v = A 1
                  · simp only [h0, h1, if_true, if_false]; rfl
                  · simp only [h0, h1, if_false]; rfl
            | brz r z o => simp only [finStep]; cases read r regs' <;> rfl
            | hop t => rfl
            | jmp a v =>
              simp only [finStep]
              cases List.mapM (fun x => read x regs') v with
              | none => rfl
              | some vs => simp only [Option.bind_some]; cases O.call st' a false vs tr' scry <;> rfl
            | jmf a v n =>
              simp only [finStep]
              cases List.mapM (fun x => read x regs') v with
              | none => rfl
              | some vs => simp only [Option.bind_some]; cases O.call st' a false vs tr' scry <;> rfl
            | jsp a r =>
              simp only [finStep]
              cases read r regs' with
              | none => rfl
              | some v => simp only [Option.bind_some]; cases O.call st' a true [v] tr' scry <;> rfl
            | jsf a r n =>
              simp only [finStep]
              cases read r regs' with
              | none => rfl
              | some v => simp only [Option.bind_some]; cases O.call st' a true [v] tr' scry <;> rfl
            | don r => simp only [finStep]; cases read r regs' <;> rfl
            | bom o => rfl
          | _ => rfl

/-- **`runFrom`, one block at a time.** -/
theorem runFrom_eq (O : Oracle σ) (bl : TM Blob) (rq : List Req) (scry : Noun) (st : σ) (regs : Regs)
    (trace : Trace) (j : Jmp) :
    runFrom O bl rq scry st regs trace j =
      (HoonMap.get bl j.there).bind fun b =>
        (blockStep O scry b (rq.filter (·.o == j.there)) st regs trace j).bind (runCont (runFrom O bl rq scry)) :=
  (runFrom.eq_1 O bl rq scry st regs trace j).trans (runBody_eq (runFrom O bl rq scry) O bl rq scry st regs trace j)

/-- **Induction on a run that returns**: a property of the runs that holds after one block, given that it holds
of the rest of the run. -/
theorem runFrom_induct {O : Oracle σ} {bl : TM Blob} {rq : List Req} {scry : Noun}
    {motive : σ → Regs → Trace → Jmp → Tone × σ → Prop}
    (step : ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (b : Blob) (x : BOut σ) (r : Tone × σ),
      HoonMap.get bl j.there = some b →
      blockStep O scry b (rq.filter (·.o == j.there)) st regs trace j = some x →
      (match x with
       | .inl r' => r' = r
       | .inr (st', regs', tr', j') => runFrom O bl rq scry st' regs' tr' j' = some r ∧ motive st' regs' tr' j' r) →
      motive st regs trace j r) :
    ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O bl rq scry st regs trace j = some r → motive st regs trace j r := by
  have key := runFrom.partial_correctness O bl rq scry
    (fun st regs trace j r => runFrom O bl rq scry st regs trace j = some r ∧ motive st regs trace j r)
    (by
      intro f ih st regs trace j r h
      have h' : runBody f O bl rq scry st regs trace j = some r := h
      rw [runBody_eq] at h'
      cases hb : HoonMap.get bl j.there with
      | none => rw [hb] at h'; cases h'
      | some b =>
        rw [hb] at h'
        simp only [Option.bind_some] at h'
        cases hx : blockStep O scry b (rq.filter (·.o == j.there)) st regs trace j with
        | none => rw [hx] at h'; cases h'
        | some x =>
          rw [hx] at h'
          simp only [Option.bind_some] at h'
          have hrun : runFrom O bl rq scry st regs trace j = some r := by
            rw [runFrom_eq, hb]; simp only [Option.bind_some]; rw [hx]; simp only [Option.bind_some]
            cases x with
            | inl r' => exact h'
            | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact (ih _ _ _ _ _ h').1
          refine ⟨hrun, step st regs trace j b x r hb hx ?_⟩
          cases x with
          | inl r' => exact Option.some.inj h'
          | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact ih _ _ _ _ _ h')
  intro st regs trace j r h
  exact (key st regs trace j r h).2

theorem ite_there_mem (c : Prop) [Decidable c] (z o : Jmp) : (if c then z else o).there ∈ [z.there, o.there] := by
  by_cases h : c <;> simp [h]

/-- The next jump of a block is a target of its terminator. -/
theorem blockStep_target {O : Oracle σ} {scry : Noun} {b : Blob} {rqs : List Req} {st : σ} {regs : Regs}
    {trace : Trace} {j : Jmp} {st' : σ} {regs' : Regs} {tr' : Trace} {j' : Jmp}
    (h : blockStep O scry b rqs st regs trace j = some (.inr (st', regs', tr', j'))) :
    j'.there ∈ finTargets b.fin := by
  unfold blockStep at h
  cases h1 : evalPass j.args b.par regs with
  | none => rw [h1] at h; cases h
  | some regs1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : List.foldlM fillReq regs1 rqs with
    | none => rw [h2] at h; cases h
    | some regs2 =>
      rw [h2] at h
      simp only [] at h
      cases h3 : runOps O scry st regs2 trace b.body with
      | none => rw [h3] at h; cases h
      | some x =>
        obtain ⟨ton, rg, tr, s⟩ := x
        rw [h3] at h
        simp only [Option.bind_some] at h
        cases ton with
        | zero p =>
          simp only [] at h
          cases hf : b.fin with
          | lti n r z o =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg with
            | none => rw [hr] at h; cases h
            | some v =>
              rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              rw [← h.2.2.2]; simp only [finTargets]; exact ite_there_mem _ z o
          | clq r z o =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg with
            | none => rw [hr] at h; cases h
            | some v =>
              rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              rw [← h.2.2.2]; simp only [finTargets]; cases v <;> simp
          | eqq l r z o =>
            rw [hf] at h; simp only [finStep] at h
            cases hl : read l rg with
            | none => rw [hl] at h; cases h
            | some x =>
              rw [hl] at h; simp only [Option.bind_some] at h
              cases hr : read r rg with
              | none => rw [hr] at h; cases h
              | some y =>
                rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
                rw [← h.2.2.2]; simp only [finTargets]; exact ite_there_mem _ z o
          | brn r z o =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg with
            | none => rw [hr] at h; cases h
            | some v =>
              rw [hr] at h; simp only [Option.bind_some] at h
              simp only [finTargets]
              split at h
              · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; rw [← h.2.2.2]; simp
              · split at h
                · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; rw [← h.2.2.2]; simp
                · cases h
          | brz r z o =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg with
            | none => rw [hr] at h; cases h
            | some v =>
              rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
              rw [← h.2.2.2]; simp only [finTargets]; exact ite_there_mem _ z o
          | hop t =>
            rw [hf] at h; simp only [finStep, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
            rw [← h.2.2.2]; simp [finTargets]
          | jmp a v =>
            rw [hf] at h; simp only [finStep] at h
            cases hv : List.mapM (fun x => read x rg) v with
            | none => rw [hv] at h; cases h
            | some vs => rw [hv] at h; simp only [Option.bind_some] at h; cases hc : O.call s a false vs tr scry <;> rw [hc] at h <;> cases h
          | jmf a v n =>
            rw [hf] at h; simp only [finStep] at h
            cases hv : List.mapM (fun x => read x rg) v with
            | none => rw [hv] at h; cases h
            | some vs => rw [hv] at h; simp only [Option.bind_some] at h; cases hc : O.call s a false vs tr scry <;> rw [hc] at h <;> cases h
          | jsp a r =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg with
            | none => rw [hr] at h; cases h
            | some v => rw [hr] at h; simp only [Option.bind_some] at h; cases hc : O.call s a true [v] tr scry <;> rw [hc] at h <;> cases h
          | jsf a r n =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg with
            | none => rw [hr] at h; cases h
            | some v => rw [hr] at h; simp only [Option.bind_some] at h; cases hc : O.call s a true [v] tr scry <;> rw [hc] at h <;> cases h
          | don r =>
            rw [hf] at h; simp only [finStep] at h
            cases hr : read r rg <;> rw [hr] at h <;> cases h
          | bom o => rw [hf] at h; cases h
        | _ => cases h

/-! ## 4. The frame principle -/

/-- The requests of a list honoured in order on a store. -/
def fills (m : Regs) (l : List Req) : Option Regs := l.foldlM fillReq m

theorem fills_nil (m : Regs) : fills m [] = some m := rfl

theorem fills_cons (m : Regs) (q : Req) (l : List Req) : fills m (q :: l) = (fillReq m q).bind (fills · l) := by
  simp [fills, List.foldlM_cons]

theorem fills_append (m : Regs) (l l' : List Req) : fills m (l ++ l') = (fills m l).bind (fills · l') := by
  simp [fills, List.foldlM_append]

/-- A block sees the requests at it only through what they do to a store. -/
theorem blockStep_congr {O : Oracle σ} {scry : Noun} {b : Blob} {rqs rqs' : List Req}
    (h : ∀ m, fills m rqs' = fills m rqs) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) :
    blockStep O scry b rqs' st regs trace j = blockStep O scry b rqs st regs trace j := by
  unfold blockStep
  cases evalPass j.args b.par regs with
  | none => rfl
  | some regs1 =>
    simp only [Option.bind_some]
    have := h regs1
    unfold fills at this
    rw [this]

/-- A block without parameters entered by a jump without arguments: the requests at it are honoured on the store
as it is. -/
theorem blockStep_enter_congr {O : Oracle σ} {scry : Noun} {b : Blob} (hpar : b.par = []) {rqs rqs' : List Req}
    {m m' : Regs} (h : fills m' rqs' = fills m rqs) (st : σ) (trace : Trace) (t : Nat) :
    blockStep O scry b rqs' st m' trace ⟨[], t⟩ = blockStep O scry b rqs st m trace ⟨[], t⟩ := by
  unfold fills at h
  unfold blockStep
  simp only [hpar, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some]
  rw [h]

/-- One direction of `runFrom_frame`. -/
theorem runFrom_frame_le {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req} (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t) :
    ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O bl rq scry st regs trace j = some r → C j.there → runFrom O bl' rq' scry st regs trace j = some r := by
  apply runFrom_induct
  intro st regs trace j b x r hb hx hrec hC
  rw [runFrom_eq, hbl _ hC, hb]
  simp only [Option.bind_some]
  rw [blockStep_congr (hrq _ hC), hx]
  simp only [Option.bind_some]
  cases x with
  | inl r' => simp only [runCont]; rw [hrec]
  | inr y =>
    obtain ⟨st', regs', tr', j'⟩ := y
    exact hrec.2 (hcl _ _ hC hb _ (blockStep_target hx))

/-- **The frame principle.**  Two codes that agree on a set of labels closed under the jumps of the first, and two
request lists that do the same to every store at every label of the set, give the same run from a label of the
set. -/
theorem runFrom_frame {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req} (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (hj : C j.there) :
    runFrom O bl' rq' scry st regs trace j = runFrom O bl rq scry st regs trace j := by
  have hcl' : ∀ o b, C o → HoonMap.get bl' o = some b → ∀ t ∈ finTargets b.fin, C t :=
    fun o b ho hb => hcl o b ho (by rw [← hbl o ho]; exact hb)
  cases h : runFrom O bl rq scry st regs trace j with
  | some r => exact runFrom_frame_le C hbl hrq hcl st regs trace j r h hj
  | none =>
    cases h' : runFrom O bl' rq' scry st regs trace j with
    | none => rfl
    | some r =>
      have := runFrom_frame_le (bl := bl') (bl' := bl) (rq := rq') (rq' := rq) C
        (fun o ho => (hbl o ho).symm) (fun o ho m => (hrq o ho m).symm) hcl' st regs trace j r h' hj
      rw [h] at this; cases this

/-- **A block that only jumps, into a block.**  In the code `bl'` the block `o` has no parameters and no ops, and
its terminator, on the store that the requests at `o` leave, jumps to `t` and changes nothing (`hfin`: a hop, or a
branch on a register that holds the value of that side); `bl'` agrees with `bl` on a set `C` of labels closed
under the jumps of `bl`, which holds the targets of the block `t` of `bl` (a block without parameters).  Then the
run of `bl'` from `o` is the run of `bl` from `t`, when the requests at `o` and then at `t` on the one side do to
the store what the requests at `t` do on the other, and the requests at every label of `C` do the same on both
sides. -/
theorem runFrom_via {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req} (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (o t : Nat) (fin : Termin) (b : Blob) (ho : HoonMap.get bl' o = some ⟨[], [], fin⟩)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hsucc : ∀ x ∈ finTargets b.fin, C x) (st : σ) (m m' : Regs) (trace : Trace)
    (hfin : ∀ m2, fills m' (rq'.filter (·.o == o)) = some m2 →
      finStep O scry fin st m2 trace = some (.inr (st, m2, trace, ⟨[], t⟩)))
    (hT : fills m' (rq'.filter (·.o == o) ++ rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runFrom O bl' rq' scry st m' trace ⟨[], o⟩ = runFrom O bl rq scry st m trace ⟨[], t⟩ := by
  rw [fills_append] at hT
  rw [runFrom_eq, runFrom_eq (bl := bl)]
  dsimp only
  simp only [ho, hb, Option.bind_some]
  have hstep : blockStep O scry ⟨[], [], fin⟩ (rq'.filter (·.o == o)) st m' trace ⟨[], o⟩ =
      match fills m' (rq'.filter (·.o == o)) with
      | Option.none => some (.inl (Tone.two trace, st))
      | some regs2 => some (.inr (st, regs2, trace, ⟨[], t⟩)) := by
    cases hf : fills m' (rq'.filter (·.o == o)) with
    | none =>
      unfold fills at hf
      simp only [blockStep, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some, hf]
    | some regs2 =>
      have h2 := hfin regs2 hf
      unfold fills at hf
      simp only [blockStep, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some, hf]
      exact h2
  rw [hstep]
  cases hf : fills m' (rq'.filter (·.o == o)) with
  | none =>
    rw [hf] at hT
    simp only [Option.bind_none] at hT
    have hx : blockStep O scry b (rq.filter (·.o == t)) st m trace ⟨[], t⟩ = some (.inl (Tone.two trace, st)) := by
      unfold fills at hT
      simp only [blockStep, hpar, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some, ← hT]
    rw [hx]; rfl
  | some regs2 =>
    rw [hf] at hT
    simp only [Option.bind_some] at hT
    simp only [Option.bind_some, runCont]
    rw [runFrom_eq, hb']
    simp only [Option.bind_some]
    rw [blockStep_enter_congr hpar hT]
    cases hx : blockStep O scry b (rq.filter (·.o == t)) st m trace ⟨[], t⟩ with
    | none => rfl
    | some x =>
      cases x with
      | inl r => rfl
      | inr y =>
        obtain ⟨st', regs', tr', j'⟩ := y
        simp only [Option.bind_some, runCont]
        exact runFrom_frame C hbl hrq hcl st' regs' tr' j' (hsucc _ (blockStep_target hx))

/-- **A hop block** to a block without parameters: the instance of `runFrom_via`. -/
theorem runFrom_hop {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req} (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (o t : Nat) (b : Blob) (ho : HoonMap.get bl' o = some ⟨[], [], Termin.hop ⟨[], t⟩⟩)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hsucc : ∀ x ∈ finTargets b.fin, C x) (st : σ) (m m' : Regs) (trace : Trace)
    (hT : fills m' (rq'.filter (·.o == o) ++ rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runFrom O bl' rq' scry st m' trace ⟨[], o⟩ = runFrom O bl rq scry st m trace ⟨[], t⟩ :=
  runFrom_via C hbl hrq hcl o t _ b ho hb hb' hpar hsucc st m m' trace (fun _ _ => rfl) hT

/-! ## 5. One block of `runSoft` (Phase E)

`runSoft` of `RunSoft.lean` is `runFrom` with two hooks at a block.  `stepX` is one block of it, `runSoft_eq` and
`runSoft_induct` are `runFrom_eq` and `runFrom_induct` for it, and the frame principle follows for two hooks
that do the same on the set of labels (`runSoft_frame`, `runSoft_via`, `runSoft_hop`).  At a block where the
hook does nothing `stepX` is `blockStep` (`stepX_inert`), and with the hook that does nothing everywhere
`runSoft` is `runFrom` (`runSoft_idle`). -/

/-- The hook does nothing at the block `o`. -/
def Hook.Inert (X : Hook σ) (o : Nat) : Prop :=
  (∀ m, X.fill o m = some (some m)) ∧ ∀ st m tr, X.jump o st m tr = some Option.none

/-- Two hooks do the same at the block `o`. -/
def Hook.Same (X' X : Hook σ) (o : Nat) : Prop :=
  (∀ m, X'.fill o m = X.fill o m) ∧ ∀ st m tr, X'.jump o st m tr = X.jump o st m tr

/-- The hook that does nothing. -/
def Hook.idle : Hook σ := ⟨fun _ m => some (some m), fun _ _ _ _ => some Option.none⟩

/-- The hook sends the run from a block of `C` to a block of `C` only. -/
def Hook.Closed (X : Hook σ) (C : Nat → Prop) : Prop :=
  ∀ o, C o → ∀ st m tr st' m' tr' j', X.jump o st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there

theorem Hook.Same.symm {X' X : Hook σ} {o : Nat} (h : Hook.Same X' X o) : Hook.Same X X' o :=
  ⟨fun m => (h.1 m).symm, fun st m tr => (h.2 st m tr).symm⟩

theorem Hook.Same.refl (X : Hook σ) (o : Nat) : Hook.Same X X o := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem Hook.Same.trans {X X' X'' : Hook σ} {o : Nat} (h : Hook.Same X'' X' o) (h' : Hook.Same X' X o) :
    Hook.Same X'' X o :=
  ⟨fun m => (h.1 m).trans (h'.1 m), fun st m tr => (h.2 st m tr).trans (h'.2 st m tr)⟩

theorem Hook.idle_inert (o : Nat) : (Hook.idle : Hook σ).Inert o := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem Hook.Inert.same {X' X : Hook σ} {o : Nat} (h' : X'.Inert o) (h : X.Inert o) : Hook.Same X' X o :=
  ⟨fun m => (h'.1 m).trans (h.1 m).symm, fun st m tr => (h'.2 st m tr).trans (h.2 st m tr).symm⟩

theorem Hook.Closed.of_same {X' X : Hook σ} {C : Nat → Prop} (h : X.Closed C) (hs : ∀ o, C o → Hook.Same X' X o) :
    X'.Closed C := by
  intro o ho st m tr st' m' tr' j' hj
  rw [(hs o ho).2] at hj
  exact h o ho st m tr st' m' tr' j' hj

/-- A block after its parameters and the requests at it: the hook on entry, the body, then the hook or the
terminator. -/
def restX (O : Oracle σ) (scry : Noun) (X : Hook σ) (o : Nat) (b : Blob) (st : σ) (regs2 : Regs) (trace : Trace) :
    Option (BOut σ) :=
  (X.fill o regs2).bind fun en =>
    match en with
    | Option.none => some (.inl (Tone.two trace, st))
    | some regs3 =>
      (runOps O scry st regs3 trace b.body).bind fun x =>
        match x.1 with
        | Tone.zero _ => (X.jump o x.2.2.2 x.2.1 x.2.2.1).bind fun w =>
            match w with
            | some y => some y
            | Option.none => finStep O scry b.fin x.2.2.2 x.2.1 x.2.2.1
        | _ => some (.inl (x.1, x.2.2.2))

/-- One block of `runSoft` entered by the jump `j` under the requests `rqs` at it. -/
def stepX (O : Oracle σ) (scry : Noun) (X : Hook σ) (b : Blob) (rqs : List Req) (st : σ) (regs : Regs)
    (trace : Trace) (j : Jmp) : Option (BOut σ) :=
  (evalPass j.args b.par regs).bind fun regs1 =>
  match rqs.foldlM fillReq regs1 with
  | Option.none => some (.inl (Tone.two trace, st))
  | some regs2 => restX O scry X j.there b st regs2 trace

/-- At a block where the hook does nothing, `stepX` is `blockStep`. -/
theorem stepX_inert {O : Oracle σ} {scry : Noun} {X : Hook σ} {b : Blob} {rqs : List Req} {st : σ} {regs : Regs}
    {trace : Trace} {j : Jmp} (h : X.Inert j.there) :
    stepX O scry X b rqs st regs trace j = blockStep O scry b rqs st regs trace j := by
  unfold stepX blockStep restX
  cases evalPass j.args b.par regs with
  | none => rfl
  | some regs1 =>
    simp only [Option.bind_some]
    cases List.foldlM fillReq regs1 rqs with
    | none => rfl
    | some regs2 =>
      simp only [h.1, Option.bind_some]
      cases runOps O scry st regs2 trace b.body with
      | none => rfl
      | some x =>
        simp only [Option.bind_some]
        cases x.1 with
        | zero p => simp only [h.2, Option.bind_some]
        | _ => rfl

/-- Two hooks that do the same at a block give the same block. -/
theorem stepX_same {O : Oracle σ} {scry : Noun} {X' X : Hook σ} {b : Blob} {rqs : List Req} {st : σ} {regs : Regs}
    {trace : Trace} {j : Jmp} (h : Hook.Same X' X j.there) :
    stepX O scry X' b rqs st regs trace j = stepX O scry X b rqs st regs trace j := by
  unfold stepX restX
  cases evalPass j.args b.par regs with
  | none => rfl
  | some regs1 =>
    simp only [Option.bind_some]
    cases List.foldlM fillReq regs1 rqs with
    | none => rfl
    | some regs2 =>
      simp only [h.1, h.2]

/-- The body of `runSoft` over a function `f` for its calls to itself (the text of `runSoft`). -/
def runBodyS (f : σ → Regs → Trace → Jmp → Option (Tone × σ)) (O : Oracle σ) (bl : TM Blob) (X : Hook σ)
    (rq : List Req) (scry : Noun) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) : Option (Tone × σ) :=
  (HoonMap.get bl j.there) >>= fun b =>
  (evalPass j.args b.par regs) >>= fun regs1 =>
  match (rq.filter (·.o == j.there)).foldlM fillReq regs1 with
  | Option.none => some (Tone.two trace, st)
  | some regs2 =>
    (X.fill j.there regs2) >>= fun en =>
    match en with
    | Option.none => some (Tone.two trace, st)
    | some regs3 =>
      (runOps O scry st regs3 trace b.body) >>= fun (ton, regs, trace, st) =>
        match ton with
        | Tone.zero _ =>
          (X.jump j.there st regs trace) >>= fun w =>
          (match w with
          | some (Sum.inl r) => some r
          | some (Sum.inr (st', regs', trace', j')) => f st' regs' trace' j'
          | Option.none =>
            (match b.fin with
            | Termin.lti n r z o => (read r regs) >>= fun v =>
                f st regs trace (if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o)
            | Termin.clq r z o => (read r regs) >>= fun v =>
                f st regs trace (match v with | Noun.cell _ _ => z | Noun.atom _ => o)
            | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
                f st regs trace (if x = y then z else o)
            | Termin.brn r z o => (read r regs) >>= fun v =>
                if v = A 0 then f st regs trace z
                else if v = A 1 then f st regs trace o
                else some (Tone.two trace, st)
            | Termin.brz r z o => (read r regs) >>= fun v =>
                f st regs trace (if v = A 0 then z else o)
            | Termin.hop t => f st regs trace t
            | Termin.jmp a v => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
            | Termin.jmf a v _ => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
            | Termin.jsp a r => (read r regs) >>= fun v => O.call st a true [v] trace scry
            | Termin.jsf a r _ => (read r regs) >>= fun v => O.call st a true [v] trace scry
            | Termin.don r => (read r regs) >>= fun v => some (Tone.zero v, st)
            | Termin.bom _ => some (Tone.two trace, st)))
        | _ => some (ton, st)

theorem runBodyS_eq (f : σ → Regs → Trace → Jmp → Option (Tone × σ)) (O : Oracle σ) (bl : TM Blob) (X : Hook σ)
    (rq : List Req) (scry : Noun) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) :
    runBodyS f O bl X rq scry st regs trace j =
      (HoonMap.get bl j.there).bind fun b =>
        (stepX O scry X b (rq.filter (·.o == j.there)) st regs trace j).bind (runCont f) := by
  unfold runBodyS stepX restX
  cases HoonMap.get bl j.there with
  | none => rfl
  | some b =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases evalPass j.args b.par regs with
    | none => rfl
    | some regs1 =>
      simp only [Option.bind_some]
      cases List.foldlM fillReq regs1 (rq.filter fun x => x.o == j.there) with
      | none => rfl
      | some regs2 =>
        simp only []
        cases X.fill j.there regs2 with
        | none => rfl
        | some en =>
          simp only [Option.bind_some]
          cases en with
          | none => rfl
          | some regs3 =>
            simp only []
            cases runOps O scry st regs3 trace b.body with
            | none => rfl
            | some x =>
              obtain ⟨ton, regs', tr', st'⟩ := x
              simp only [Option.bind_some]
              cases ton with
              | zero p =>
                simp only []
                cases X.jump j.there st' regs' tr' with
                | none => rfl
                | some w =>
                  simp only [Option.bind_some]
                  cases w with
                  | some y =>
                    cases y with
                    | inl r => rfl
                    | inr y => obtain ⟨a1, a2, a3, a4⟩ := y; rfl
                  | none =>
                    simp only []
                    cases b.fin with
                    | lti n r z o => simp only [finStep]; cases read r regs' <;> rfl
                    | clq r z o => simp only [finStep]; cases read r regs' <;> rfl
                    | eqq l r z o =>
                      simp only [finStep]
                      cases read l regs' with
                      | none => rfl
                      | some x => simp only [Option.bind_some]; cases read r regs' <;> rfl
                    | brn r z o =>
                      simp only [finStep]
                      cases read r regs' with
                      | none => rfl
                      | some v =>
                        simp only [Option.bind_some]
                        by_cases h0 : v = A 0
                        · simp only [h0, if_true]; rfl
                        · by_cases h1 : v = A 1
                          · simp only [h0, h1, if_true, if_false]; rfl
                          · simp only [h0, h1, if_false]; rfl
                    | brz r z o => simp only [finStep]; cases read r regs' <;> rfl
                    | hop t => rfl
                    | jmp a v =>
                      simp only [finStep]
                      cases List.mapM (fun x => read x regs') v with
                      | none => rfl
                      | some vs => simp only [Option.bind_some]; cases O.call st' a false vs tr' scry <;> rfl
                    | jmf a v n =>
                      simp only [finStep]
                      cases List.mapM (fun x => read x regs') v with
                      | none => rfl
                      | some vs => simp only [Option.bind_some]; cases O.call st' a false vs tr' scry <;> rfl
                    | jsp a r =>
                      simp only [finStep]
                      cases read r regs' with
                      | none => rfl
                      | some v => simp only [Option.bind_some]; cases O.call st' a true [v] tr' scry <;> rfl
                    | jsf a r n =>
                      simp only [finStep]
                      cases read r regs' with
                      | none => rfl
                      | some v => simp only [Option.bind_some]; cases O.call st' a true [v] tr' scry <;> rfl
                    | don r => simp only [finStep]; cases read r regs' <;> rfl
                    | bom o => rfl
              | _ => rfl

/-- **`runSoft`, one block at a time.** -/
theorem runSoft_eq (O : Oracle σ) (bl : TM Blob) (X : Hook σ) (rq : List Req) (scry : Noun) (st : σ) (regs : Regs)
    (trace : Trace) (j : Jmp) :
    runSoft O bl X rq scry st regs trace j =
      (HoonMap.get bl j.there).bind fun b =>
        (stepX O scry X b (rq.filter (·.o == j.there)) st regs trace j).bind
          (runCont (runSoft O bl X rq scry)) :=
  (runSoft.eq_1 O bl X rq scry st regs trace j).trans
    (runBodyS_eq (runSoft O bl X rq scry) O bl X rq scry st regs trace j)

/-- **Induction on a run of `runSoft` that returns.** -/
theorem runSoft_induct {O : Oracle σ} {bl : TM Blob} {X : Hook σ} {rq : List Req} {scry : Noun}
    {motive : σ → Regs → Trace → Jmp → Tone × σ → Prop}
    (step : ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (b : Blob) (x : BOut σ) (r : Tone × σ),
      HoonMap.get bl j.there = some b →
      stepX O scry X b (rq.filter (·.o == j.there)) st regs trace j = some x →
      (match x with
       | .inl r' => r' = r
       | .inr (st', regs', tr', j') =>
          runSoft O bl X rq scry st' regs' tr' j' = some r ∧ motive st' regs' tr' j' r) →
      motive st regs trace j r) :
    ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st regs trace j = some r → motive st regs trace j r := by
  have key := runSoft.partial_correctness O bl X rq scry
    (fun st regs trace j r => runSoft O bl X rq scry st regs trace j = some r ∧ motive st regs trace j r)
    (by
      intro f ih st regs trace j r h
      have h' : runBodyS f O bl X rq scry st regs trace j = some r := h
      rw [runBodyS_eq] at h'
      cases hb : HoonMap.get bl j.there with
      | none => rw [hb] at h'; cases h'
      | some b =>
        rw [hb] at h'
        simp only [Option.bind_some] at h'
        cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st regs trace j with
        | none => rw [hx] at h'; cases h'
        | some x =>
          rw [hx] at h'
          simp only [Option.bind_some] at h'
          have hrun : runSoft O bl X rq scry st regs trace j = some r := by
            rw [runSoft_eq, hb]; simp only [Option.bind_some]; rw [hx]; simp only [Option.bind_some]
            cases x with
            | inl r' => exact h'
            | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact (ih _ _ _ _ _ h').1
          refine ⟨hrun, step st regs trace j b x r hb hx ?_⟩
          cases x with
          | inl r' => exact Option.some.inj h'
          | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact ih _ _ _ _ _ h')
  intro st regs trace j r h
  exact (key st regs trace j r h).2

/-- **With the hook that does nothing, `runSoft` is `runFrom`.** -/
theorem runSoft_idle (O : Oracle σ) (bl : TM Blob) (rq : List Req) (scry : Noun) (st : σ) (regs : Regs)
    (trace : Trace) (j : Jmp) :
    runSoft O bl Hook.idle rq scry st regs trace j = runFrom O bl rq scry st regs trace j := by
  have d1 : ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O bl rq scry st regs trace j = some r → runSoft O bl Hook.idle rq scry st regs trace j = some r := by
    apply runFrom_induct
    intro st regs trace j b x r hb hx hrec
    rw [runSoft_eq, hb]
    simp only [Option.bind_some]
    rw [stepX_inert (Hook.idle_inert _), hx]
    simp only [Option.bind_some]
    cases x with
    | inl r' => simp only [runCont]; rw [hrec]
    | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact hrec.2
  have d2 : ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl Hook.idle rq scry st regs trace j = some r → runFrom O bl rq scry st regs trace j = some r := by
    apply runSoft_induct
    intro st regs trace j b x r hb hx hrec
    rw [stepX_inert (Hook.idle_inert _)] at hx
    rw [runFrom_eq, hb]
    simp only [Option.bind_some]
    rw [hx]
    simp only [Option.bind_some]
    cases x with
    | inl r' => simp only [runCont]; rw [hrec]
    | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact hrec.2
  cases h : runFrom O bl rq scry st regs trace j with
  | some r => exact d1 st regs trace j r h
  | none =>
    cases h' : runSoft O bl Hook.idle rq scry st regs trace j with
    | none => rfl
    | some r => rw [d2 st regs trace j r h'] at h; cases h

/-- The next jump of a block of `runSoft` is a target of its terminator, or the hook's. -/
theorem stepX_target {O : Oracle σ} {scry : Noun} {X : Hook σ} {b : Blob} {rqs : List Req} {st : σ} {regs : Regs}
    {trace : Trace} {j : Jmp} {st' : σ} {regs' : Regs} {tr' : Trace} {j' : Jmp}
    (h : stepX O scry X b rqs st regs trace j = some (.inr (st', regs', tr', j'))) :
    j'.there ∈ finTargets b.fin ∨
      ∃ st0 m0 tr0, X.jump j.there st0 m0 tr0 = some (some (.inr (st', regs', tr', j'))) := by
  unfold stepX restX at h
  cases h1 : evalPass j.args b.par regs with
  | none => rw [h1] at h; cases h
  | some regs1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : List.foldlM fillReq regs1 rqs with
    | none => rw [h2] at h; cases h
    | some regs2 =>
      rw [h2] at h
      simp only [] at h
      cases h3 : X.fill j.there regs2 with
      | none => rw [h3] at h; cases h
      | some en =>
        rw [h3] at h
        simp only [Option.bind_some] at h
        cases en with
        | none => cases h
        | some regs3 =>
          simp only [] at h
          cases h4 : runOps O scry st regs3 trace b.body with
          | none => rw [h4] at h; cases h
          | some x =>
            obtain ⟨ton, rg, tr, s⟩ := x
            rw [h4] at h
            simp only [Option.bind_some] at h
            cases ton with
            | zero p =>
              simp only [] at h
              cases h5 : X.jump j.there s rg tr with
              | none => rw [h5] at h; cases h
              | some w =>
                rw [h5] at h
                simp only [Option.bind_some] at h
                cases w with
                | some y =>
                  simp only [Option.some.injEq] at h
                  rw [h] at h5
                  exact Or.inr ⟨s, rg, tr, h5⟩
                | none =>
                  simp only [] at h
                  have hb : blockStep O scry ⟨[], [], b.fin⟩ [] s rg tr ⟨[], j.there⟩ =
                      some (.inr (st', regs', tr', j')) := by
                    simpa [blockStep, evalPass, evalPassLoop, runOps] using h
                  have ht := blockStep_target hb
                  exact Or.inl ht
            | _ => cases h

/-- A block of `runSoft` sees the requests at it only through what they do to a store. -/
theorem stepX_congr {O : Oracle σ} {scry : Noun} {X : Hook σ} {b : Blob} {rqs rqs' : List Req}
    (h : ∀ m, fills m rqs' = fills m rqs) (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) :
    stepX O scry X b rqs' st regs trace j = stepX O scry X b rqs st regs trace j := by
  unfold stepX
  cases evalPass j.args b.par regs with
  | none => rfl
  | some regs1 =>
    simp only [Option.bind_some]
    have := h regs1
    unfold fills at this
    rw [this]

/-- A block without parameters entered by a jump without arguments, in `runSoft`. -/
theorem stepX_enter_congr {O : Oracle σ} {scry : Noun} {X : Hook σ} {b : Blob} (hpar : b.par = [])
    {rqs rqs' : List Req} {m m' : Regs} (h : fills m' rqs' = fills m rqs) (st : σ) (trace : Trace) (t : Nat) :
    stepX O scry X b rqs' st m' trace ⟨[], t⟩ = stepX O scry X b rqs st m trace ⟨[], t⟩ := by
  unfold fills at h
  unfold stepX
  simp only [hpar, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some]
  rw [h]

/-- One direction of `runSoft_frame`. -/
theorem runSoft_frame_le {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C) :
    ∀ (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st regs trace j = some r → C j.there →
        runSoft O bl' X' rq' scry st regs trace j = some r := by
  apply runSoft_induct
  intro st regs trace j b x r hb hx hrec hC
  rw [runSoft_eq, hbl _ hC, hb]
  simp only [Option.bind_some]
  rw [stepX_same (hX _ hC), stepX_congr (hrq _ hC), hx]
  simp only [Option.bind_some]
  cases x with
  | inl r' => simp only [runCont]; rw [hrec]
  | inr y =>
    obtain ⟨st', regs', tr', j'⟩ := y
    refine hrec.2 ?_
    cases stepX_target hx with
    | inl ht => exact hcl _ _ hC hb _ ht
    | inr hj => obtain ⟨st0, m0, tr0, hj⟩ := hj; exact hXc _ hC _ _ _ _ _ _ _ hj

/-- **The frame principle for `runSoft`.**  Two codes that agree on a set of labels closed under the jumps of the
first and of its hook, two request lists that do the same to every store at every label of the set, and two
hooks that do the same there, give the same run from a label of the set. -/
theorem runSoft_frame {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (st : σ) (regs : Regs) (trace : Trace) (j : Jmp) (hj : C j.there) :
    runSoft O bl' X' rq' scry st regs trace j = runSoft O bl X rq scry st regs trace j := by
  have hcl' : ∀ o b, C o → HoonMap.get bl' o = some b → ∀ t ∈ finTargets b.fin, C t :=
    fun o b ho hb => hcl o b ho (by rw [← hbl o ho]; exact hb)
  cases h : runSoft O bl X rq scry st regs trace j with
  | some r => exact runSoft_frame_le C hbl hrq hX hcl hXc st regs trace j r h hj
  | none =>
    cases h' : runSoft O bl' X' rq' scry st regs trace j with
    | none => rfl
    | some r =>
      have := runSoft_frame_le (bl := bl') (bl' := bl) (X := X') (X' := X) (rq := rq') (rq' := rq) C
        (fun o ho => (hbl o ho).symm) (fun o ho m => (hrq o ho m).symm) (fun o ho => (hX o ho).symm) hcl'
        (hXc.of_same hX) st regs trace j r h' hj
      rw [h] at this; cases this

/-- **A block that only jumps, into a block, in `runSoft`**: `runFrom_via` with two hooks that do the same on
`C` and at `t`, the hook of the new code doing nothing at `o`. -/
theorem runSoft_via {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (o t : Nat) (fin : Termin) (b : Blob) (ho : HoonMap.get bl' o = some ⟨[], [], fin⟩) (hXo : X'.Inert o)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m' : Regs) (trace : Trace)
    (hfin : ∀ m2, fills m' (rq'.filter (·.o == o)) = some m2 →
      finStep O scry fin st m2 trace = some (.inr (st, m2, trace, ⟨[], t⟩)))
    (hT : fills m' (rq'.filter (·.o == o) ++ rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m' trace ⟨[], o⟩ = runSoft O bl X rq scry st m trace ⟨[], t⟩ := by
  rw [fills_append] at hT
  rw [runSoft_eq, runSoft_eq (bl := bl)]
  dsimp only
  simp only [ho, hb, Option.bind_some]
  rw [stepX_inert (j := ⟨[], o⟩) hXo]
  have hstep : blockStep O scry ⟨[], [], fin⟩ (rq'.filter (·.o == o)) st m' trace ⟨[], o⟩ =
      match fills m' (rq'.filter (·.o == o)) with
      | Option.none => some (.inl (Tone.two trace, st))
      | some regs2 => some (.inr (st, regs2, trace, ⟨[], t⟩)) := by
    cases hf : fills m' (rq'.filter (·.o == o)) with
    | none =>
      unfold fills at hf
      simp only [blockStep, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some, hf]
    | some regs2 =>
      have h2 := hfin regs2 hf
      unfold fills at hf
      simp only [blockStep, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some, hf]
      exact h2
  rw [hstep]
  cases hf : fills m' (rq'.filter (·.o == o)) with
  | none =>
    rw [hf] at hT
    simp only [Option.bind_none] at hT
    have hx : stepX O scry X b (rq.filter (·.o == t)) st m trace ⟨[], t⟩ = some (.inl (Tone.two trace, st)) := by
      unfold fills at hT
      simp only [stepX, hpar, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some, ← hT]
    rw [hx]; rfl
  | some regs2 =>
    rw [hf] at hT
    simp only [Option.bind_some] at hT
    simp only [Option.bind_some, runCont]
    rw [runSoft_eq, hb']
    simp only [Option.bind_some]
    rw [stepX_same (j := ⟨[], t⟩) hXt, stepX_enter_congr hpar hT]
    cases hx : stepX O scry X b (rq.filter (·.o == t)) st m trace ⟨[], t⟩ with
    | none => rfl
    | some x =>
      cases x with
      | inl r => rfl
      | inr y =>
        obtain ⟨st', regs', tr', j'⟩ := y
        simp only [Option.bind_some, runCont]
        refine runSoft_frame C hbl hrq hX hcl hXc st' regs' tr' j' ?_
        cases stepX_target hx with
        | inl ht => exact hsucc _ ht
        | inr hj => obtain ⟨st0, m0, tr0, hj⟩ := hj; exact hsuccX _ _ _ _ _ _ _ hj

/-- **A hop block** to a block without parameters, in `runSoft`. -/
theorem runSoft_hop {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (o t : Nat) (b : Blob) (ho : HoonMap.get bl' o = some ⟨[], [], Termin.hop ⟨[], t⟩⟩) (hXo : X'.Inert o)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m' : Regs) (trace : Trace)
    (hT : fills m' (rq'.filter (·.o == o) ++ rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m' trace ⟨[], o⟩ = runSoft O bl X rq scry st m trace ⟨[], t⟩ :=
  runSoft_via C hbl hrq hX hcl hXc o t _ b ho hXo hb hb' hpar hXt hsucc hsuccX st m m' trace (fun _ _ => rfl) hT

end Formalization.SkaModel.RunSpec
