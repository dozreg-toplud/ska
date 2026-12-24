import lemmas.RunS.RunSoftEmitCuts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+soft-try` (Fable 5.2, 2026-12-17, track RN1)

`+soft-try` (Hoon line 5643, `softTry`) emits the blocks of one try of a soft call that is being closed: the
noun in `src` is taken apart into NEW registers (`tem`, by `+mono-try-call`); where it has every cell of the
need the block `good` hands the new registers and the flag `pre` to the parameters of the block `merge`, which
are the registers of the need and the flag `f`; where it has not, the block `bad` hands a 0 for every register
and a 1 for the flag.  `merge` goes on to `nxt`.

* `putAll`: registers receive nouns in order.  `fill_putAll`: `fillNeed` of a need without `%lax` is `putAll`
  of what `split` gives for its shape.
* `evalPassLoop_moves`: the moves of `+eval-pass` for arguments that hold nouns and are no parameters.
* `monoTryLoop_nolax`: `+mono-try-call` crashes on a need that holds a `%lax`.
* `soft_try`: the law.  From the block that `+soft-try` gives, with the noun `x` where the open code reads `src`
  (`unproxy cond src`), the run reaches `nxt` with a store that below the old `re-gen` is: the need filled with
  `x` and the flag `f` holding what `pre` held, where `x` fits the need; the store before with 0 in every
  register of the need and 1 in `f`, where it does not.

The premise `soft nxt = none`: `+soft-try` does not read the table of the open calls, so the law is used (`soft_try_noSoft`)
on the state without the record of the call that is being closed (the last try of `flag` goes on to the block
of the bond of that call). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Registers that receive nouns in order -/

/-- The registers receive the nouns, front to back; a register named twice keeps the later noun. -/
def putAll : List Nat → List Noun → Regs → Regs
  | [], _, m => m
  | _ :: _, [], m => m
  | r :: rs, v :: vs, m => putAll rs vs (HoonMap.put m r (some v))

theorem putAll_append : ∀ (l1 : List Nat) (v1 : List Noun) (l2 : List Nat) (v2 : List Noun) (m : Regs),
    l1.length = v1.length → putAll (l1 ++ l2) (v1 ++ v2) m = putAll l2 v2 (putAll l1 v1 m)
  | [], [], _, _, _, _ => rfl
  | r :: rs, v :: vs, l2, v2, m, h =>
    putAll_append rs vs l2 v2 (HoonMap.put m r (some v)) (by simpa using h)
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h

theorem putAll_get_notin : ∀ (rs : List Nat) (vs : List Noun) (m : Regs) (y : Nat), y ∉ rs →
    HoonMap.get (putAll rs vs m) y = HoonMap.get m y
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | r :: rs, v :: vs, m, y, h => by
    have h' : y ≠ r ∧ y ∉ rs := by simpa using h
    show HoonMap.get (putAll rs vs (HoonMap.put m r (some v))) y = _
    rw [putAll_get_notin rs vs _ y h'.2, HoonMap.get_put, if_neg h'.1]

theorem putAll_congr : ∀ (rs : List Nat) (vs : List Noun) (m m' : Regs) (y : Nat),
    HoonMap.get m' y = HoonMap.get m y → HoonMap.get (putAll rs vs m') y = HoonMap.get (putAll rs vs m) y
  | [], _, _, _, _, h => h
  | _ :: _, [], _, _, _, h => h
  | r :: rs, v :: vs, m, m', y, h => by
    show HoonMap.get (putAll rs vs (HoonMap.put m' r (some v))) y =
      HoonMap.get (putAll rs vs (HoonMap.put m r (some v))) y
    exact putAll_congr rs vs _ _ y (by rw [HoonMap.get_put, HoonMap.get_put, h])

/-- Registers of which none is named twice hold the nouns they received. -/
theorem putAll_vals : ∀ (rs : List Nat) (vs : List Noun) (m : Regs), rs.Nodup → rs.length = vs.length →
    rs.map (fun r => HoonMap.get (putAll rs vs m) r) = vs.map (fun v => some (some v))
  | [], [], _, _, _ => rfl
  | r :: rs, v :: vs, m, hn, hl => by
    have hn' : r ∉ rs ∧ rs.Nodup := by simpa using hn
    show HoonMap.get (putAll rs vs (HoonMap.put m r (some v))) r ::
        rs.map (fun r' => HoonMap.get (putAll rs vs (HoonMap.put m r (some v))) r') =
      some (some v) :: vs.map (fun v => some (some v))
    rw [putAll_get_notin rs vs _ r hn'.1, HoonMap.get_put, if_pos rfl, putAll_vals rs vs _ hn'.2 (by simpa using hl)]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

/-- Registers that all receive the noun `c` hold it. -/
theorem putAll_const (c : Noun) : ∀ (rs : List Nat) (m : Regs) (y : Nat), y ∈ rs →
    HoonMap.get (putAll rs (rs.map fun _ => c) m) y = some (some c)
  | [], _, _, h => by simp at h
  | r :: rs, m, y, h => by
    show HoonMap.get (putAll rs (rs.map fun _ => c) (HoonMap.put m r (some c))) y = _
    by_cases hy : y ∈ rs
    · exact putAll_const c rs _ y hy
    · have e : y = r := by simpa [hy] using h
      rw [putAll_get_notin rs _ _ y hy, e, HoonMap.get_put, if_pos rfl]

/-- **A need without `%lax` is filled by `putAll`** of the parts that `split` gives for its shape, and the parts
are as many as its registers. -/
theorem fill_putAll (f : Form) : ∀ (n : Need) (v : Noun) (m : Regs), ordNoLax (needToOrd n) = true →
    fillNeed f n v m = (split (needToOrd n) v).map (fun vs => putAll (flattenNeed n) vs m) ∧
    ∀ vs, split (needToOrd n) v = some vs → vs.length = (flattenNeed n).length
  | Need.none, v, m, _ => ⟨by cases v <;> rfl, by
      intro vs h
      have h' : some [] = some vs := by cases v <;> exact h
      cases h'; rfl⟩
  | Need.this r, v, m, _ => ⟨by rw [fillNeed_this]; cases v <;> rfl, by
      intro vs h
      have h' : some [v] = some vs := by cases v <;> exact h
      cases h'; rfl⟩
  | Need.lax _ _ _ _, _, _, hl => by simp [needToOrd, ordNoLax] at hl
  | Need.pair p q, Noun.atom k, m, _ => ⟨rfl, fun vs h => by
      have h' : (none : Option (List Noun)) = some vs := h
      cases h'⟩
  | Need.pair p q, Noun.cell a b, m, hl => by
    have hl' : ordNoLax (needToOrd p) = true ∧ ordNoLax (needToOrd q) = true := by
      simpa [needToOrd, ordNoLax] using hl
    have ep := fun m => fill_putAll f p a m hl'.1
    have eq := fun m => fill_putAll f q b m hl'.2
    refine ⟨?_, ?_⟩
    · show (fillNeed f p a m).bind (fillNeed f q b) =
        ((split (needToOrd p) a).bind fun x => (split (needToOrd q) b).bind fun y => some (x ++ y)).map
          (fun vs => putAll (flattenNeed p ++ flattenNeed q) vs m)
      rw [(ep m).1]
      cases e1 : split (needToOrd p) a with
      | none => rfl
      | some l =>
        show fillNeed f q b (putAll (flattenNeed p) l m) =
          ((split (needToOrd q) b).bind fun y => some (l ++ y)).map
            (fun vs => putAll (flattenNeed p ++ flattenNeed q) vs m)
        rw [(eq _).1]
        cases e2 : split (needToOrd q) b with
        | none => rfl
        | some r =>
          show some (putAll (flattenNeed q) r (putAll (flattenNeed p) l m)) =
            some (putAll (flattenNeed p ++ flattenNeed q) (l ++ r) m)
          rw [putAll_append _ _ _ _ _ ((ep m).2 l e1).symm]
    · intro vs h
      have h' : ((split (needToOrd p) a).bind fun x => (split (needToOrd q) b).bind fun y => some (x ++ y)) =
          some vs := h
      cases e1 : split (needToOrd p) a with
      | none => rw [e1] at h'; cases h'
      | some l =>
        cases e2 : split (needToOrd q) b with
        | none => rw [e1, e2] at h'; cases h'
        | some r =>
          rw [e1, e2] at h'
          cases h'
          show (l ++ r).length = (flattenNeed p ++ flattenNeed q).length
          rw [List.length_append, List.length_append, (ep m).2 l e1, (eq m).2 r e2]
  | Need.both rn p q, Noun.atom k, m, _ => ⟨rfl, fun vs h => by
      have h' : (none : Option (List Noun)) = some vs := h
      cases h'⟩
  | Need.both rn p q, Noun.cell a b, m, hl => by
    have hl' : ordNoLax (needToOrd p) = true ∧ ordNoLax (needToOrd q) = true := by
      simpa [needToOrd, ordNoLax] using hl
    have ep := fun m => fill_putAll f p a m hl'.1
    have eq := fun m => fill_putAll f q b m hl'.2
    refine ⟨?_, ?_⟩
    · show (fillNeed f p a (HoonMap.put m rn (some (Noun.cell a b)))).bind (fillNeed f q b) =
        ((split (needToOrd p) a).bind fun x => (split (needToOrd q) b).bind fun y =>
          some (Noun.cell a b :: (x ++ y))).map
          (fun vs => putAll (rn :: (flattenNeed p ++ flattenNeed q)) vs m)
      rw [(ep _).1]
      cases e1 : split (needToOrd p) a with
      | none => rfl
      | some l =>
        show fillNeed f q b (putAll (flattenNeed p) l (HoonMap.put m rn (some (Noun.cell a b)))) =
          ((split (needToOrd q) b).bind fun y => some (Noun.cell a b :: (l ++ y))).map
            (fun vs => putAll (rn :: (flattenNeed p ++ flattenNeed q)) vs m)
        rw [(eq _).1]
        cases e2 : split (needToOrd q) b with
        | none => rfl
        | some r =>
          show some (putAll (flattenNeed q) r (putAll (flattenNeed p) l
              (HoonMap.put m rn (some (Noun.cell a b))))) =
            some (putAll (flattenNeed p ++ flattenNeed q) (l ++ r) (HoonMap.put m rn (some (Noun.cell a b))))
          rw [putAll_append _ _ _ _ _ ((ep m).2 l e1).symm]
    · intro vs h
      have h' : ((split (needToOrd p) a).bind fun x => (split (needToOrd q) b).bind fun y =>
          some (Noun.cell a b :: (x ++ y))) = some vs := h
      cases e1 : split (needToOrd p) a with
      | none => rw [e1] at h'; cases h'
      | some l =>
        cases e2 : split (needToOrd q) b with
        | none => rw [e1, e2] at h'; cases h'
        | some r =>
          rw [e1, e2] at h'
          cases h'
          show (l ++ r).length + 1 = (flattenNeed p ++ flattenNeed q).length + 1
          rw [List.length_append, List.length_append, (ep m).2 l e1, (eq m).2 r e2]

/-- A noun fits a need without `%lax` exactly when `split` gives its parts. -/
theorem fits_split (n : Need) (v : Noun) (hl : ordNoLax (needToOrd n) = true) :
    fits n v = (split (needToOrd n) v).isSome := by
  rw [← fillNeed_isSome whole n v HoonMap.empty, (fill_putAll whole n v HoonMap.empty hl).1]
  cases split (needToOrd n) v <;> rfl

/-! ## 2. The moves of `+eval-pass` -/

/-- `+eval-pass` where no argument is a parameter. -/
theorem evalPass_ok (args : List (Option Nat)) (par : List Nat) (m : Regs)
    (h : ∀ r, some r ∈ args → r ∉ par) : evalPass args par m = evalPassLoop args par m := by
  unfold evalPass
  rw [if_pos]
  rw [List.all_eq_true]
  intro a ha
  cases a with
  | none => rfl
  | some r => simpa using h r ha

/-- **The moves of `+eval-pass`**: arguments that hold the nouns `vs` and are none of the parameters `dsts`
leave `putAll dsts vs`. -/
theorem evalPassLoop_moves : ∀ (srcs dsts : List Nat) (vs : List Noun) (A : List (Option Nat)) (P : List Nat)
    (M : Regs), dsts.length = vs.length → (∀ a ∈ srcs, a ∉ dsts) →
    srcs.map (fun r => HoonMap.get M r) = vs.map (fun v => some (some v)) →
    evalPassLoop (srcs.map some ++ A) (dsts ++ P) M = evalPassLoop A P (putAll dsts vs M) := by
  intro srcs
  induction srcs with
  | nil =>
    intro dsts vs A P M hl _ hv
    cases vs with
    | nil =>
      cases dsts with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons _ _ => simp at hv
  | cons a srcs ih =>
    intro dsts vs A P M hl hd hv
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      cases dsts with
      | nil => simp at hl
      | cons d dsts =>
        have hv' : HoonMap.get M a = some (some v) ∧
            srcs.map (fun r => HoonMap.get M r) = vs.map (fun v => some (some v)) := by simpa using hv
        have hnd : ∀ x ∈ srcs, x ≠ d := fun x hx e =>
          hd x (List.mem_cons_of_mem _ hx) (by rw [e]; exact List.mem_cons_self)
        have hm : move a d M = some (HoonMap.put M d (some v)) := by simp [move, hv'.1]
        show (move a d M).bind (evalPassLoop (srcs.map some ++ A) (dsts ++ P)) =
          evalPassLoop A P (putAll dsts vs (HoonMap.put M d (some v)))
        rw [hm]
        show evalPassLoop (srcs.map some ++ A) (dsts ++ P) (HoonMap.put M d (some v)) = _
        exact ih dsts vs A P _ (by simpa using hl)
          (fun x hx hxd => hd x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hxd)) (by
            rw [← hv'.2]
            exact List.map_congr_left (fun x hx => by rw [HoonMap.get_put, if_neg (hnd x hx)]))

/-- One argument that holds a noun, to one parameter. -/
theorem evalPassLoop_one (a p : Nat) (M : Regs) (v : Noun) (h : HoonMap.get M a = some (some v)) :
    evalPassLoop [some a] [p] M = some (HoonMap.put M p (some v)) := by
  simp [evalPassLoop, move, h]

/-! ## 3. The three blocks of a try -/

/-- A block without body that hops, entered with arguments that `+eval-pass` takes, no request at it. -/
theorem blockStep_pass (O : Oracle σ) (scry : Noun) (par : List Nat) (j : Jmp) (args : List (Option Nat))
    (t : Nat) (st : σ) (m m2 : Regs) (tr : Trace) (h : evalPass args par m = some m2) :
    blockStep O scry ⟨par, [], Termin.hop j⟩ [] st m tr ⟨args, t⟩ = some (.inr (st, m2, tr, j)) := by
  simp [blockStep, h, runOps, finStep]

/-- A block `[~ ~ %hop j]` entered without arguments, no request at it. -/
theorem blockStep_hop0 (O : Oracle σ) (scry : Noun) (j : Jmp) (st : σ) (m : Regs) (tr : Trace) (t : Nat) :
    blockStep O scry ⟨[], [], Termin.hop j⟩ [] st m tr ⟨[], t⟩ = some (.inr (st, m, tr, j)) := by
  simp [blockStep, evalPass, evalPassLoop, runOps, finStep]

/-- The block `[~ ~[[%imm 0 z] [%imm 1 o]] %hop j]` entered without arguments, no request at it. -/
theorem blockStep_imm2 (O : Oracle σ) (scry : Noun) (z o : Nat) (j : Jmp) (st : σ) (m : Regs) (tr : Trace)
    (t : Nat) :
    blockStep O scry ⟨[], [Pole.imm (A 0) z, Pole.imm (A 1) o], Termin.hop j⟩ [] st m tr ⟨[], t⟩ =
      some (.inr (st, HoonMap.put (HoonMap.put m z (some (A 0))) o (some (A 1)), tr, j)) := by
  simp [blockStep, evalPass, evalPassLoop, runOps, execPole, localPole, finStep, store]

/-- `+mono-try-call` crashes on a need that holds a `%lax` (`%lax-in-a-shape`). -/
theorem monoTryLoop_nolax (fail : Nat) : ∀ (ned : Need) (r o : Nat) (s : GenSf TM) (p : Nat × GenSf TM),
    liftS (monoTryLoop fail ned r o) s = some p → ordNoLax (needToOrd ned) = true
  | Need.none, _, _, _, _, _ => rfl
  | Need.this _, _, _, _, _, _ => rfl
  | Need.lax _ _ _ _, _, _, _, _, h => by simp [monoTryLoop, liftS, crashM] at h
  | Need.pair h t, r, o, s, p, hrun => by
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    simp only [needToOrd, ordNoLax, Bool.and_eq_true]
    exact ⟨monoTryLoop_nolax fail h _ _ _ _ hlh, monoTryLoop_nolax fail t _ _ _ _ hlt⟩
  | Need.both rn h t, r, o, s, p, hrun => by
    unfold monoTryLoop at hrun
    obtain ⟨rt, s1, h1, hrun⟩ := liftS_bind_some hrun
    obtain ⟨rh, s2, h2, hrun⟩ := liftS_bind_some hrun
    obtain ⟨ot, sT, hlt, hrun⟩ := liftS_bind_some hrun
    obtain ⟨oh, sH, hlh, hrun⟩ := liftS_bind_some hrun
    simp only [needToOrd, ordNoLax, Bool.and_eq_true]
    exact ⟨monoTryLoop_nolax fail h _ _ _ _ hlh, monoTryLoop_nolax fail t _ _ _ _ hlt⟩

/-- The block `merge` of a try: its parameters are the registers of the need and the flag. -/
def tryMerge (ned : Need) (f nxt : Nat) : Blob := ⟨flattenNeed ned ++ [f], [], Termin.hop (jmp0 nxt)⟩

/-- The block `good` of a try: the new registers and the flag of the tries before, to `merge`. -/
def tryGood (tem : Need) (pre merge : Nat) : Blob :=
  ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], merge⟩⟩

/-- The block `bad` of a try: a 0 for every register of the need and a 1 for the flag, to `merge`. -/
def tryBad (ned : Need) (zer one merge : Nat) : Blob :=
  ⟨[], [Pole.imm (A 0) zer, Pole.imm (A 1) one],
    Termin.hop ⟨(flattenNeed ned).map (fun _ => some zer) ++ [some one], merge⟩⟩

/-! ## 4. The law -/

set_option maxHeartbeats 3200000 in
/-- **The law of `+soft-try`** (Hoon line 5643).  `(soft-try src ned pre f nxt)` from the state `s` gives the
state `s'` and the block `n`.  Nothing old is changed (`MonoExt`), and `n` is a new block without parameters.
In any code `bl` that has the new blocks, with no hook and no request at them but at `n`: the run from `n`, with
the noun `x` where the open code reads `src` once the requests at `n` are honoured (store `m`), is the run from
`nxt` with a store `m'` that below `re-gen` of `s` is

* where `x` fits the need: the need filled with `x` on `m`, but `f` holds the noun `v` that `pre` held;
* where it does not: `m`, but every register of the need holds 0 and `f` holds 1.

The premises: `nxt` is an old block and no block of a bond; the registers of the need and `f` are no proxies;
what the open code reads for `pre` is no register of the need and is not `f` (`+eval-pass` checks it). -/
theorem soft_try (src : Nat) (ned : Need) (pre f nxt : Nat) (s s' : GenSf TM) (n : Nat)
    (hrun : liftS (softTry src ned pre f nxt) s = some (n, s')) (hok : StOK s)
    (hsn : HoonMap.get s.soft nxt = none) (hnxt : nxt < s.g.bo)
    (hsrc : src < s.g.re) (hpre : pre < s.g.re) (hf : f < s.g.re)
    (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re)
    (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) (hcf : HoonMap.get s.g.cond f = none)
    (hpo : unproxy s.g.cond pre ∉ flattenNeed ned) (hpf : unproxy s.g.cond pre ≠ f) :
    MonoExt s s' ∧
    (s.g.bo < n ∧ n < s'.g.bo ∧ ∃ b, HoonMap.get (unpM s'.g) n = some b ∧ b.par = []) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        (y ≠ n → rq.filter (·.o == y) = [])) →
      ∀ (st : σ) (m0 m : Regs) (tr : Trace) (x v : Noun),
        fills m0 (rq.filter (·.o == n)) = some m → read (unproxy s.g.cond src) m = some x →
        (fits ned x = true → read (unproxy s.g.cond pre) m = some v) →
        ∃ m', runSoft O bl X rq scry st m0 tr ⟨[], n⟩ = runSoft O bl X rq scry st m' tr ⟨[], nxt⟩ ∧
          (fits ned x = true → ∃ mF, fillNeed whole ned x m = some mF ∧
            ∀ y, y < s.g.re → HoonMap.get m' y = if y = f then some (some v) else HoonMap.get mF y) ∧
          (fits ned x = false → ∀ y, y < s.g.re → HoonMap.get m' y =
            if y = f then some (some (A 1)) else
              if y ∈ flattenNeed ned then some (some (A 0)) else HoonMap.get m y) := by
  unfold softTry at hrun
  -- the block `merge`
  obtain ⟨mg, s1, h1, hrun⟩ := liftS_bind_some hrun
  have e1 : some (mg, s1) = some (s.g.bo, emitS s (tryMerge ned f nxt)) :=
    h1.symm.trans (emit_eq s _ hok.nodrop)
  cases e1
  have X1 := MonoExt.emit' hok (tryMerge ned f nxt)
    (by intro t ht; simp [tryMerge, finTargets, jmp0] at ht; rw [ht]; exact hsn)
    (by intro t ht; simp [tryMerge, finTargets, jmp0] at ht; rw [ht]; exact hnxt)
    (by intro x hx
        have hx' : x ∈ flattenNeed ned ∨ x = f ∨ x ∈ flattenNeed ned ∨ x = f := by
          simpa [tryMerge, Opt.blockDefs] using hx
        rcases hx' with h | h | h | h
        · exact hreg x h
        · rw [h]; exact hf
        · exact hreg x h
        · rw [h]; exact hf)
    (by intro x hx; simp [tryMerge, Opt.finRegs, Opt.jmpRegs, jmp0] at hx)
  -- the new registers
  obtain ⟨tem, s2, ha, hrun⟩ := liftS_bind_some hrun
  obtain ⟨M, rfl, hM, hnd, hreg2, hord, _⟩ := alloc_rew' ha
  have hM' : s.g.re ≤ M := hM
  have hreg2' : ∀ k ∈ flattenNeed tem, s.g.re ≤ k ∧ k < M := hreg2
  have X2 : MonoExt (emitS s (tryMerge ned f nxt)) (rew (emitS s (tryMerge ned f nxt)) M) :=
    ⟨StOK_rew X1.ok hM, Nat.le_refl _, hM, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  -- the block `good`
  obtain ⟨gd, s3, h3, hrun⟩ := liftS_bind_some hrun
  have e3 : some (gd, s3) = some (s.g.bo + 1, emitS (rew (emitS s (tryMerge ned f nxt)) M)
      (tryGood tem pre s.g.bo)) := h3.symm.trans (emit_eq _ _ X2.ok.nodrop)
  cases e3
  have X3 := MonoExt.emit' X2.ok (tryGood tem pre s.g.bo)
    (by intro t ht; simp [tryGood, finTargets] at ht; rw [ht]; exact soft_none_of_ge hok (Nat.le_refl _))
    (by intro t ht; simp [tryGood, finTargets] at ht; rw [ht]; exact Nat.lt_succ_self _)
    (by intro x hx; simp [tryGood, Opt.blockDefs] at hx)
    (by intro x hx
        have hx' : x ∈ flattenNeed tem ∨ x = pre := by
          simpa [tryGood, Opt.finRegs, Opt.jmpRegs, List.filterMap_append] using hx
        rcases hx' with h | h
        · exact (hreg2' x h).2
        · rw [h]; exact Nat.lt_of_lt_of_le hpre hM')
  -- the registers `zero` and `one`, the block `bad`
  obtain ⟨zer, s4, h4, hrun⟩ := liftS_bind_some hrun
  have e4 : some (zer, s4) = some (M, reS (emitS (rew (emitS s (tryMerge ned f nxt)) M)
      (tryGood tem pre s.g.bo))) := h4.symm.trans (re_eq _)
  cases e4
  obtain ⟨one, s5, h5, hrun⟩ := liftS_bind_some hrun
  have e5 : some (one, s5) = some (M + 1, reS (reS (emitS (rew (emitS s (tryMerge ned f nxt)) M)
      (tryGood tem pre s.g.bo)))) := h5.symm.trans (re_eq _)
  cases e5
  have ok5 := StOK_re (StOK_re X3.ok)
  obtain ⟨bd, s6, h6, hrun⟩ := liftS_bind_some hrun
  have e6 : some (bd, s6) = some (s.g.bo + 2, emitS (reS (reS (emitS (rew (emitS s (tryMerge ned f nxt)) M)
      (tryGood tem pre s.g.bo)))) (tryBad ned M (M + 1) s.g.bo)) := h6.symm.trans (emit_eq _ _ ok5.nodrop)
  cases e6
  have X6 := MonoExt.emit' ok5 (tryBad ned M (M + 1) s.g.bo)
    (by intro t ht; simp [tryBad, finTargets] at ht; rw [ht]; exact soft_none_of_ge hok (Nat.le_refl _))
    (by intro t ht; simp [tryBad, finTargets] at ht; rw [ht]
        show s.g.bo < s.g.bo + 1 + 1; omega)
    (by intro x hx
        have hx' : x = M ∨ x = M + 1 := by simpa [tryBad, Opt.blockDefs, Opt.aliasDst] using hx
        show x < M + 1 + 1; omega)
    (by intro x hx
        have hx' : x = M ∨ x = M + 1 ∨ (∃ x, x ∈ flattenNeed ned) ∧ M = x ∨ x = M + 1 := by
          simpa [tryBad, Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, List.filterMap_append, List.filterMap_map,
            Function.comp_def] using hx
        show x < M + 1 + 1
        rcases hx' with h | h | ⟨_, h⟩ | h <;> omega)
  -- the blocks of `+mono-try-call`
  have hrun' : liftS (monoTryLoop (s.g.bo + 2) tem src (s.g.bo + 1)) _ = some (n, s') := hrun
  have hno : ordNoLax (needToOrd tem) = true := monoTryLoop_nolax _ _ _ _ _ _ hrun'
  have hnoN : ordNoLax (needToOrd ned) = true := by rw [← hord]; exact hno
  obtain ⟨⟨XL, _⟩, DL, PL⟩ := mono_loopU (s.g.bo + 2) tem src (s.g.bo + 1) _ s' n hrun' X6.ok
    ⟨soft_none_of_ge hok (Nat.le_succ _), soft_none_of_ge hok (Nat.le_add_right _ 2)⟩
    (by show src < M + 1 + 1; omega)
    (fun k hk => by have := (hreg2' k hk).2; show k < M + 1 + 1; omega)
    (fun k hk => cond_none_of_ge hok (hreg2' k hk).1)
    (by show s.g.bo + 1 < s.g.bo + 1 + 1 + 1; omega) (by show s.g.bo + 2 < s.g.bo + 1 + 1 + 1; omega)
  have hbo' : s.g.bo + 3 ≤ s'.g.bo := XL.bo_le
  -- the three blocks in the open code of `s'`
  have hupre : unproxy s.g.cond pre < s.g.re := unproxy_lt' hok hpre
  have eM : HoonMap.get (unpM s'.g) s.g.bo = some ⟨flattenNeed ned ++ [f], [], Termin.hop ⟨[], nxt⟩⟩ := by
    rw [(X2.trans (X3.trans ((MonoExt.re X3.ok).trans ((MonoExt.re (StOK_re X3.ok)).trans
      (X6.trans XL))))).frame s.g.bo (Nat.lt_succ_self _)]
    exact get_unpM_emit_self' s _ _ (renBlob_joinB _ _ _ (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact unproxy_fix (hcn x h)
      · rw [List.mem_singleton.mp h]; exact unproxy_fix hcf))
  have eG : HoonMap.get (unpM s'.g) (s.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some (unproxy s.g.cond pre)], s.g.bo⟩⟩ := by
    rw [((MonoExt.re X3.ok).trans ((MonoExt.re (StOK_re X3.ok)).trans (X6.trans XL))).frame (s.g.bo + 1)
      (Nat.lt_succ_self _)]
    refine get_unpM_emit_self' (rew (emitS s (tryMerge ned f nxt)) M) _ _ ?_
    show renBlob (unproxy s.g.cond) (tryGood tem pre s.g.bo) = _
    simp only [tryGood, renBlob, renFin, renJmp, List.map_nil, List.map_append, List.map_cons, Option.map_some,
      map_some_fix (fun x hx => unproxy_fix (cond_none_of_ge hok (hreg2' x hx).1))]
  have eB : HoonMap.get (unpM s'.g) (s.g.bo + 2) = some (tryBad ned M (M + 1) s.g.bo) := by
    rw [XL.frame (s.g.bo + 2) (Nat.lt_succ_self _)]
    refine get_unpM_emit_self' (reS (reS (emitS (rew (emitS s (tryMerge ned f nxt)) M)
      (tryGood tem pre s.g.bo)))) _ _ ?_
    show renBlob (unproxy s.g.cond) (tryBad ned M (M + 1) s.g.bo) = _
    have uM : unproxy s.g.cond M = M := unproxy_fix (cond_none_of_ge hok hM')
    have uM1 : unproxy s.g.cond (M + 1) = M + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ_of_le hM'))
    simp [tryBad, renBlob, renPole, renFin, renJmp, uM, uM1, Function.comp_def]
  refine ⟨X1.trans (X2.trans (X3.trans ((MonoExt.re X3.ok).trans ((MonoExt.re (StOK_re X3.ok)).trans
    (X6.trans XL))))), ?_, ?_⟩
  · rcases DL with ⟨e, _⟩ | ⟨hge, hlt, hb⟩
    · exact ⟨by omega, by omega, _, e ▸ eG, rfl⟩
    · have hge' : s.g.bo + 3 ≤ n := hge
      exact ⟨by omega, hlt, hb⟩
  intro σ O scry bl X rq H st m0 m tr x v hfil hx hv
  have hsn' : s.g.bo < n := by
    rcases DL with ⟨e, _⟩ | ⟨hge, _, _⟩
    · omega
    · have hge' : s.g.bo + 3 ≤ n := hge
      omega
  obtain ⟨hbM, hIM, hfM⟩ := H s.g.bo (Nat.le_refl _) (by omega)
  obtain ⟨hbG, hIG, hfG⟩ := H (s.g.bo + 1) (by omega) (by omega)
  obtain ⟨hbB, hIB, hfB⟩ := H (s.g.bo + 2) (by omega) (by omega)
  rw [eM] at hbM
  rw [eG] at hbG
  rw [eB] at hbB
  have hfM' := hfM (by omega)
  -- to the block `good` or to the block `bad`
  have key : ∃ m1 mF, fillNeed whole (trim tem x) x m = some mF ∧ Agree (M + 2) mF m1 ∧
      (fits tem x = true → runSoft O bl X rq scry st m0 tr ⟨[], n⟩ =
        (blockStep O scry ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some (unproxy s.g.cond pre)],
          s.g.bo⟩⟩ [] st m1 tr ⟨[], s.g.bo + 1⟩).bind (runCont (runSoft O bl X rq scry))) ∧
      (fits tem x = false → runSoft O bl X rq scry st m0 tr ⟨[], n⟩ =
        (blockStep O scry (tryBad ned M (M + 1) s.g.bo) [] st m1 tr ⟨[], s.g.bo + 2⟩).bind
          (runCont (runSoft O bl X rq scry))) := by
    rcases DL with ⟨e, et⟩ | ⟨hge, hlt, _⟩
    · subst e
      subst et
      refine ⟨m, m, rfl, Agree.refl _ _, fun _ => ?_, fun h => ?_⟩
      · rw [runSoft_stepI (j := ⟨[], s.g.bo + 1⟩) hbG hIG, blockStep_fills _ _ _ rfl _ _ _ _ _ _ hfil]
      · rw [fits_none] at h; cases h
    · have hge' : s.g.bo + 3 ≤ n := hge
      obtain ⟨m1, mF, e, hF, hA⟩ := PL O scry bl X rq
        (fun y hy1 hy2 => H y (Nat.le_trans (Nat.le_add_right _ 3) hy1) hy2) st m0 m tr x
        (fun e => by omega) (fun _ => hfil) hx
      refine ⟨m1, mF, hF, hA, fun hft => ?_, fun hft => ?_⟩
      · rw [e, if_pos hft, runSoft_stepI (j := ⟨[], s.g.bo + 1⟩) hbG hIG, hfG (by omega)]
      · rw [e, if_neg (by rw [hft]; decide), runSoft_stepI (j := ⟨[], s.g.bo + 2⟩) hbB hIB, hfB (by omega)]
  obtain ⟨m1, mF, hF, hA, kG, kB⟩ := key
  have hAm : ∀ y, y < s.g.re → HoonMap.get m1 y = HoonMap.get m y := fun y hy => by
    rw [hA y (by omega)]
    exact fillNeed_get whole (trim tem x) x m mF hF y (fun hk => by
      have := (hreg2' y (trim_regs tem x y hk)).1
      omega)
  -- the block `merge`, entered with arguments that `+eval-pass` takes
  have hmerge : ∀ (args : List (Option Nat)) (ma mb : Regs),
      evalPass args (flattenNeed ned ++ [f]) ma = some mb →
      runSoft O bl X rq scry st ma tr ⟨args, s.g.bo⟩ = runSoft O bl X rq scry st mb tr ⟨[], nxt⟩ := by
    intro args ma mb h
    rw [runSoft_stepI (j := ⟨args, s.g.bo⟩) hbM hIM, hfM', blockStep_pass O scry _ _ _ _ st ma mb tr h]
    rfl
  cases hs : split (needToOrd ned) x with
  | some vs =>
    have hft : fits tem x = true := by rw [fits_split tem x hno, hord, hs]; rfl
    have hfn : fits ned x = true := by rw [fits_split ned x hnoN, hs]; rfl
    have hlen : vs.length = (flattenNeed tem).length :=
      (fill_putAll whole tem x m hno).2 vs (by rw [hord]; exact hs)
    have hlenN : vs.length = (flattenNeed ned).length := (fill_putAll whole ned x m hnoN).2 vs hs
    have emF : mF = putAll (flattenNeed tem) vs m := by
      have h1 := (fill_putAll whole tem x m hno).1
      rw [hord, hs] at h1
      rw [trim_fits tem x hft, h1] at hF
      exact (Option.some.inj hF).symm
    have hvals : (flattenNeed tem).map (fun r => HoonMap.get m1 r) = vs.map (fun v => some (some v)) := by
      rw [← putAll_vals (flattenNeed tem) vs m hnd hlen.symm, ← emF]
      exact List.map_congr_left (fun r hr => hA r (by have := (hreg2' r hr).2; omega))
    have hgp : HoonMap.get (putAll (flattenNeed ned) vs m1) (unproxy s.g.cond pre) = some (some v) := by
      rw [putAll_get_notin _ _ _ _ hpo, hAm _ hupre]
      exact get_of_read (hv hfn)
    have hpass : evalPass ((flattenNeed tem).map some ++ [some (unproxy s.g.cond pre)]) (flattenNeed ned ++ [f])
        m1 = some (HoonMap.put (putAll (flattenNeed ned) vs m1) f (some v)) := by
      rw [evalPass_ok _ _ _ (fun r hr => by
        have hr' : r ∈ flattenNeed tem ∨ r = unproxy s.g.cond pre := by simpa using hr
        intro hin
        rcases hr' with h | h
        · have h1 := (hreg2' r h).1
          rcases List.mem_append.mp hin with h2 | h2
          · have := hreg r h2; omega
          · have := List.mem_singleton.mp h2; omega
        · rw [h] at hin
          rcases List.mem_append.mp hin with h2 | h2
          · exact hpo h2
          · exact hpf (List.mem_singleton.mp h2)),
        evalPassLoop_moves (flattenNeed tem) (flattenNeed ned) vs _ _ m1 hlenN.symm
          (fun a ha hin => by have := (hreg2' a ha).1; have := hreg a hin; omega) hvals,
        evalPassLoop_one _ _ _ v hgp]
    refine ⟨HoonMap.put (putAll (flattenNeed ned) vs m1) f (some v), ?_, fun _ => ?_, fun h => ?_⟩
    · rw [kG hft, blockStep_hop0]
      exact hmerge _ _ _ hpass
    · refine ⟨putAll (flattenNeed ned) vs m, ?_, fun y hy => ?_⟩
      · rw [(fill_putAll whole ned x m hnoN).1, hs]; rfl
      · rw [HoonMap.get_put]
        by_cases hyf : y = f
        · rw [if_pos hyf, if_pos hyf]
        · rw [if_neg hyf, if_neg hyf]
          exact putAll_congr _ _ _ _ y (hAm y hy)
    · rw [hfn] at h; cases h
  | none =>
    have hft : fits tem x = false := by rw [fits_split tem x hno, hord, hs]; rfl
    have hfn : fits ned x = false := by rw [fits_split ned x hnoN, hs]; rfl
    have hgz : HoonMap.get (HoonMap.put (HoonMap.put m1 M (some (A 0))) (M + 1) (some (A 1))) M =
        some (some (A 0)) := by
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
    have hgo : HoonMap.get (putAll (flattenNeed ned) ((flattenNeed ned).map fun _ => A 0)
        (HoonMap.put (HoonMap.put m1 M (some (A 0))) (M + 1) (some (A 1)))) (M + 1) = some (some (A 1)) := by
      rw [putAll_get_notin _ _ _ _ (fun hin => by have := hreg _ hin; omega), HoonMap.get_put, if_pos rfl]
    have eArgs : (flattenNeed ned).map (fun _ => some M) = ((flattenNeed ned).map (fun _ => M)).map some := by
      rw [List.map_map]; rfl
    have hpass : evalPass ((flattenNeed ned).map (fun _ => some M) ++ [some (M + 1)]) (flattenNeed ned ++ [f])
        (HoonMap.put (HoonMap.put m1 M (some (A 0))) (M + 1) (some (A 1))) =
        some (HoonMap.put (putAll (flattenNeed ned) ((flattenNeed ned).map fun _ => A 0)
          (HoonMap.put (HoonMap.put m1 M (some (A 0))) (M + 1) (some (A 1)))) f (some (A 1))) := by
      rw [evalPass_ok _ _ _ (fun r hr => by
        have hr' : (∃ x, x ∈ flattenNeed ned) ∧ M = r ∨ r = M + 1 := by simpa using hr
        intro hin
        have hr2 : s.g.re ≤ r := by
          rcases hr' with ⟨_, h⟩ | h <;> omega
        rcases List.mem_append.mp hin with h2 | h2
        · have := hreg r h2; omega
        · have := List.mem_singleton.mp h2; omega),
        eArgs, evalPassLoop_moves ((flattenNeed ned).map fun _ => M) (flattenNeed ned)
          ((flattenNeed ned).map fun _ => A 0) _ _ _ (by simp)
          (fun a ha hin => by
            have ha' : a = M := by
              obtain ⟨_, _, e⟩ := List.mem_map.mp ha
              exact e.symm
            have := hreg a hin; omega)
          (by rw [List.map_map, List.map_map]; exact List.map_congr_left (fun _ _ => hgz)),
        evalPassLoop_one _ _ _ (A 1) hgo]
    refine ⟨HoonMap.put (putAll (flattenNeed ned) ((flattenNeed ned).map fun _ => A 0)
      (HoonMap.put (HoonMap.put m1 M (some (A 0))) (M + 1) (some (A 1)))) f (some (A 1)), ?_, fun h => ?_,
      fun _ y hy => ?_⟩
    · rw [kB hft, tryBad, blockStep_imm2]
      exact hmerge _ _ _ hpass
    · rw [hfn] at h; cases h
    · rw [HoonMap.get_put]
      by_cases hyf : y = f
      · rw [if_pos hyf, if_pos hyf]
      · rw [if_neg hyf, if_neg hyf]
        by_cases hyn : y ∈ flattenNeed ned
        · rw [if_pos hyn]; exact putAll_const (A 0) _ _ y hyn
        · rw [if_neg hyn, putAll_get_notin _ _ _ y hyn, HoonMap.get_put, if_neg (by omega), HoonMap.get_put,
            if_neg (by omega)]
          exact hAm y hy

/-! ## 5. The law on a state with open soft calls

`+soft-try` runs while a soft call is being closed, and the last try of `flag` goes on to the block of the bond
of that call, so `soft nxt = none` does not hold of the state itself, and the state after is not well formed
with the record still there (the block `merge` jumps to a block of a bond and is no head).  `+soft-try` does not
read the tables of the open calls and labels: the law holds on the state without them (`noSoft`). -/

/-- The state without its open soft calls and its soft labels. -/
def noSoft (s : GenSf TM) : GenSf TM := ⟨s.g, HoonMap.empty, HoonMap.empty⟩

/-- A well formed state without its open soft calls and labels is well formed. -/
theorem StOK_noSoft {s : GenSf TM} (h : StOK s) : StOK (noSoft s) := by
  have hs : ∀ o, HoonMap.get (noSoft s).soft o = none := fun o => HoonMap.get_empty o
  have hp : ∀ l, HoonMap.get (noSoft s).sofp l = none := fun l => HoonMap.get_empty l
  obtain ⟨rank, hr, _⟩ := h.acyc
  exact ⟨h.nodrop, h.lab, ⟨rank, hr, fun o e he => (by rw [hs o] at he; cases he)⟩, h.defs, h.cond, h.uses,
    fun l p hl => (by rw [hp l] at hl; cases hl), h.tagl,
    ⟨fun x b _ t _ c hc => (by rw [hs t] at hc; cases hc),
     fun o c hc => (by rw [hs o] at hc; cases hc),
     fun l sp c hl => (by rw [hp l] at hl; cases hl),
     fun x b _ _ t _ => hs t,
     fun l sp c hl => (by rw [hp l] at hl; cases hl),
     fun l1 l2 p1 p2 h1 => (by rw [hp l1] at h1; cases h1),
     SoftShape.ofNone hs, fun o c hc => (by rw [hs o] at hc; cases hc),
     fun o c _ _ hc => (by rw [hs o] at hc; cases hc)⟩,
    ⟨fun o e he => (by rw [hs o] at he; cases he), fun o e he => (by rw [hs o] at he; cases he),
     fun o e he => (by rw [hs o] at he; cases he), fun o e he => (by rw [hs o] at he; cases he),
     fun l p hl => (by rw [hp l] at hl; cases hl), fun o e he => (by rw [hs o] at he; cases he)⟩, h.zero⟩

/-- **The law of `+soft-try` on a state with open soft calls**: `soft_try` of the state without its open calls
and labels.  `nxt` may be the block of a bond.  The tables of the calls and labels are not changed. -/
theorem soft_try_noSoft (src : Nat) (ned : Need) (pre f nxt : Nat) (s s' : GenSf TM) (n : Nat)
    (hrun : liftS (softTry src ned pre f nxt) s = some (n, s')) (hok : StOK s) (hnxt : nxt < s.g.bo)
    (hsrc : src < s.g.re) (hpre : pre < s.g.re) (hf : f < s.g.re)
    (hreg : ∀ k ∈ flattenNeed ned, k < s.g.re)
    (hcn : ∀ k ∈ flattenNeed ned, HoonMap.get s.g.cond k = none) (hcf : HoonMap.get s.g.cond f = none)
    (hpo : unproxy s.g.cond pre ∉ flattenNeed ned) (hpf : unproxy s.g.cond pre ≠ f) :
    (MonoExt (noSoft s) (noSoft s') ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp) ∧
    (s.g.bo < n ∧ n < s'.g.bo ∧ ∃ b, HoonMap.get (unpM s'.g) n = some b ∧ b.par = []) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req),
      (∀ y, s.g.bo ≤ y → y < s'.g.bo → HoonMap.get bl y = HoonMap.get (unpM s'.g) y ∧ X.Inert y ∧
        (y ≠ n → rq.filter (·.o == y) = [])) →
      ∀ (st : σ) (m0 m : Regs) (tr : Trace) (x v : Noun),
        fills m0 (rq.filter (·.o == n)) = some m → read (unproxy s.g.cond src) m = some x →
        (fits ned x = true → read (unproxy s.g.cond pre) m = some v) →
        ∃ m', runSoft O bl X rq scry st m0 tr ⟨[], n⟩ = runSoft O bl X rq scry st m' tr ⟨[], nxt⟩ ∧
          (fits ned x = true → ∃ mF, fillNeed whole ned x m = some mF ∧
            ∀ y, y < s.g.re → HoonMap.get m' y = if y = f then some (some v) else HoonMap.get mF y) ∧
          (fits ned x = false → ∀ y, y < s.g.re → HoonMap.get m' y =
            if y = f then some (some (A 1)) else
              if y ∈ flattenNeed ned then some (some (A 0)) else HoonMap.get m y) := by
  have hg : ∃ g', softTry src ned pre f nxt s.g = some (n, g') ∧ s' = { s with g := g' } := by
    cases e : softTry src ned pre f nxt s.g with
    | none => simp [liftS, e] at hrun
    | some p =>
      simp [liftS, e] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨p.2, rfl, rfl⟩
  obtain ⟨g', e, rfl⟩ := hg
  have hrun0 : liftS (softTry src ned pre f nxt) (noSoft s) = some (n, noSoft { s with g := g' }) := by
    show (softTry src ned pre f nxt s.g).map (fun p => (p.1, ({ noSoft s with g := p.2 } : GenSf TM))) = _
    rw [e]; rfl
  obtain ⟨X, D, P⟩ := soft_try src ned pre f nxt (noSoft s) (noSoft { s with g := g' }) n hrun0 (StOK_noSoft hok)
    (HoonMap.get_empty _) hnxt hsrc hpre hf hreg hcn hcf hpo hpf
  exact ⟨⟨X, rfl, rfl⟩, D, P⟩

end Formalization.SkaModel.RunSpec
