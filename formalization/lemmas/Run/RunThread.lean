import lemmas.Run.RunFork

/-! # The threading of `+sect`, on the code (track RN1, 2026-12-11)

After the two branches of a `%6`, `+sect` (Hoon line 5812) threads every proxy `k -> [df tag]` that a branch made
for a block outside the region of the branches: the join block gets a new parameter `tn`, the end block of the
branch passes `df` to it, the end block of the other branch passes nothing, and `cond` becomes `k -> [tn tag]`.

    spine:  the blocks of the branch from its `then` on         :: the same code on the two sides
    E:      [~ ~ %hop J (new arguments) (old arguments)]        :: the end block of the branch
    J:      [(new parameters) (old parameters) ~ %hop t]        :: the join
    after:  blocks that read `k` read `tn` where they read `df`

This file is about two codes and one store, with no state of the compiler in it.

1. `TRel`: the stores of the two sides after the join.  `evalPass_thread`: the pass into the join with the new
   arguments and parameters in front.
2. `ThreadBlk`, `blockStep_thread`: a block after the join, renamed by `u` on one side and by `u'` on the other.
3. `runFrom_thread`: **the run of the threaded code from a block of the spine is the run of the code before.**
   The spine keeps an invariant `I1` of the store, which at the end block gives that every register passed is
   written (a move from a register never written is stuck); the blocks after the join keep `I2`, which is how a
   caller says which side of a branch is taken.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The pass into the join -/

/-- `Z` lists the new parameters of the join, each with what the end block passes to it: a register or nothing.
The stores of the two sides after the join agree below `N`, and a new parameter that was passed a register holds
on the threaded side what the register holds on the other. -/
def TRel (N : Nat) (Z : List (Option Nat × Nat)) (m m' : Regs) : Prop :=
  Agree N m m' ∧ ∀ d tn, (some d, tn) ∈ Z → HoonMap.get m' tn = HoonMap.get m d

theorem evalPassLoop_thread {N : Nat} : ∀ (Z : List (Option Nat × Nat)) (args : List (Option Nat))
    (par : List Nat) (m m' : Regs), Agree N m m' → (∀ e ∈ Z, N ≤ e.2) →
    (∀ d tn, (some d, tn) ∈ Z → d < N ∧ (HoonMap.get m d).isSome = true) → (Z.map (·.2)).Nodup →
    (∀ r ∈ args.filterMap id, r < N) → (∀ p ∈ par, p < N) →
    match evalPassLoop args par m, evalPassLoop (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m' with
    | none, none => True
    | some a, some a' => Agree N a a' ∧ ∀ d tn, (some d, tn) ∈ Z → HoonMap.get a' tn = HoonMap.get m d
    | _, _ => False
  | [], args, par, m, m', hA, _, _, _, ha, hp => by
    simp only [List.map_nil, List.nil_append]
    rcases (evalPassLoop_agree args par m m' hA ha hp).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hB, _, _⟩
    · rw [e1, e2]; trivial
    · rw [e1, e2]; exact ⟨hB, fun d tn h => by cases h⟩
  | (x, t) :: Z, args, par, m, m', hA, hN, hZ, hnd, ha, hp => by
    have htN : N ≤ t := hN (x, t) (by simp)
    have hnd' : (t :: Z.map (·.2)).Nodup := hnd
    obtain ⟨htZ, hndZ⟩ := List.nodup_cons.1 hnd'
    have key : ∀ (m'' : Regs), Agree N m m'' → (∀ d, x = some d → HoonMap.get m'' t = HoonMap.get m d) →
        match evalPassLoop args par m, evalPassLoop (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m'' with
        | none, none => True
        | some a, some a' =>
          Agree N a a' ∧ ∀ d tn, (some d, tn) ∈ (x, t) :: Z → HoonMap.get a' tn = HoonMap.get m d
        | _, _ => False := by
      intro m'' hA'' hx
      have ih := evalPassLoop_thread Z args par m m'' hA'' (fun e he => hN e (List.mem_cons_of_mem _ he))
        (fun d tn h => hZ d tn (List.mem_cons_of_mem _ h)) hndZ ha hp
      revert ih
      cases evalPassLoop args par m with
      | none =>
        cases evalPassLoop (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m'' with
        | none => intro _; trivial
        | some a' => intro ih; exact ih.elim
      | some a =>
        cases e2 : evalPassLoop (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m'' with
        | none => intro ih; exact ih.elim
        | some a' =>
          intro ih
          refine ⟨ih.1, ?_⟩
          intro d tn h
          rcases List.mem_cons.1 h with h | h
          · cases h
            rw [evalPassLoop_get _ _ _ _ e2 t (by
              intro hc
              rcases List.mem_append.1 hc with hc | hc
              · exact htZ hc
              · have := hp t hc; omega)]
            exact hx d rfl
          · exact ih.2 d tn h
    simp only [List.map_cons, List.cons_append, evalPassLoop]
    cases x with
    | none =>
      simp only [Option.bind_some]
      exact key (poison t m') (hA.put_right t none htN) (fun d h => by cases h)
    | some d =>
      obtain ⟨hdN, hds⟩ := hZ d t (by simp)
      simp only [move]
      rw [hA d hdN]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hds
      rw [hv]
      simp only [Option.map_some, Option.bind_some]
      exact key _ (hA.put_right t v htN) (fun d' h => by cases h; rw [HoonMap.get_put, if_pos rfl, hv])

/-- `+eval-pass` with its check read as a statement: no argument is a parameter. -/
theorem evalPass_check (args : List (Option Nat)) (par : List Nat) (m : Regs) :
    evalPass args par m = if (∀ r ∈ args.filterMap id, r ∉ par) then evalPassLoop args par m else none := by
  unfold evalPass
  by_cases h : ∀ r ∈ args.filterMap id, r ∉ par
  · rw [if_pos h, if_pos]
    rw [List.all_eq_true]
    intro a ha
    cases a with
    | none => rfl
    | some r =>
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact h r (List.mem_filterMap.2 ⟨some r, ha, rfl⟩)
  · rw [if_neg h, if_neg]
    intro hc
    rw [List.all_eq_true] at hc
    apply h
    intro r hr
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 hr
    cases a with
    | none => cases e
    | some r' =>
      have e' : r' = r := Option.some.inj e
      subst e'
      have := hc _ ha
      simpa using this

/-- **The pass into the threaded join.**  The new parameters are from `N` on and distinct; a register passed to
one is below `N`, is no old parameter and is written.  Then the pass with the new arguments and parameters in
front is stuck when the old pass is, and else leaves stores related by `TRel`. -/
theorem evalPass_thread {N : Nat} (Z : List (Option Nat × Nat)) (args : List (Option Nat)) (par : List Nat)
    (m m' : Regs) (hA : Agree N m m') (hN : ∀ e ∈ Z, N ≤ e.2)
    (hZ : ∀ d tn, (some d, tn) ∈ Z → d < N ∧ d ∉ par ∧ (HoonMap.get m d).isSome = true)
    (hnd : (Z.map (·.2)).Nodup) (ha : ∀ r ∈ args.filterMap id, r < N) (hp : ∀ p ∈ par, p < N) :
    match evalPass args par m, evalPass (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m' with
    | none, none => True
    | some a, some a' => TRel N Z a a'
    | _, _ => False := by
  have hiff : (∀ r ∈ (Z.map (·.1) ++ args).filterMap id, r ∉ Z.map (·.2) ++ par) ↔
      ∀ r ∈ args.filterMap id, r ∉ par := by
    constructor
    · intro h r hr hc
      exact h r (by rw [List.filterMap_append]; exact List.mem_append_right _ hr) (List.mem_append_right _ hc)
    · intro h r hr hc
      rw [List.filterMap_append] at hr
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨a, ha', e⟩ := List.mem_filterMap.1 hr
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha'
        have e' : e0.1 = some r := e
        have hmem : (some r, e0.2) ∈ Z := by rw [← e']; exact he0
        obtain ⟨hdN, hdp, _⟩ := hZ r e0.2 hmem
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨e1, he1, hee⟩ := List.mem_map.1 hc
          have := hN e1 he1
          omega
        · exact hdp hc
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨e1, he1, hee⟩ := List.mem_map.1 hc
          have := hN e1 he1
          have := ha r hr
          omega
        · exact h r hr hc
  rw [evalPass_check args par m, evalPass_check _ _ m']
  by_cases hc : ∀ r ∈ args.filterMap id, r ∉ par
  · rw [if_pos hc, if_pos (hiff.2 hc)]
    have h := evalPassLoop_thread Z args par m m' hA hN (fun d tn h => ⟨(hZ d tn h).1, (hZ d tn h).2.2⟩) hnd ha hp
    revert h
    cases e1 : evalPassLoop args par m with
    | none =>
      cases evalPassLoop (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m' with
      | none => intro _; trivial
      | some a' => intro h; exact h.elim
    | some a =>
      cases evalPassLoop (Z.map (·.1) ++ args) (Z.map (·.2) ++ par) m' with
      | none => intro h; exact h.elim
      | some a' =>
        intro h
        exact ⟨h.1, fun d tn hm => by
          rw [h.2 d tn hm, evalPassLoop_get args par m a e1 d (hZ d tn hm).2.1]⟩
  · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h))]
    trivial

/-! ## 2. A block after the join -/

/-- Two related outcomes of a block, with what the two give of their stores. -/
theorem ORel.both {R R' : Regs → Regs → Prop} {J : Jmp → Prop} {a b : Option (BOut σ)} (h : ORel R J a b)
    (hk : ∀ st m tr j st' m' tr' j', a = some (.inr (st, m, tr, j)) → b = some (.inr (st', m', tr', j')) →
      R m m' → R' m m') : ORel R' J a b := by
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
          exact ⟨h.1, h.2.1, h.2.2.1, hk _ _ _ _ _ _ _ _ rfl rfl h.2.2.2.1, h.2.2.2.2⟩

/-- A block after the join, `raw`, read with the proxies as before (`u`) and as threaded (`u'`), under the
requests `rqs`.  Every register it names is below `N` as before.  The two readings agree on the parameters, on
every register written and on the arguments of the jumps, and none of these is a register passed to the join.
A register read is the same in both readings, or a register passed to the join read as the parameter it was
passed to.  No request names a register passed to the join. -/
structure ThreadBlk (N : Nat) (Z : List (Option Nat × Nat)) (u u' : Nat → Nat) (raw : Blob) (rqs : List Req) :
    Prop where
  par : ∀ p ∈ raw.par, u p = u' p ∧ u p < N ∧ ∀ d tn, (some d, tn) ∈ Z → u p ≠ d
  dst : ∀ p ∈ raw.body, ∀ x, Opt.aliasDst p = some x → u x = u' x ∧ ∀ d tn, (some d, tn) ∈ Z → u x ≠ d
  jmp : ∀ j ∈ Opt.getJmps raw.fin, ∀ x ∈ Opt.jmpRegs j, u x = u' x
  use : ∀ x, (x ∈ raw.body.flatMap Opt.poleRegs ∨ x ∈ Opt.finRegs raw.fin) →
    u x < N ∧ (u x = u' x ∨ (some (u x), u' x) ∈ Z)
  rq : ∀ q ∈ rqs, ∀ r ∈ flattenNeed q.sur.ned, r < N ∧ ∀ d tn, (some d, tn) ∈ Z → r ≠ d

/-- **A block after the join on the two sides**: the same outcome, with stores related by `TRel` again. -/
theorem blockStep_thread {N : Nat} {Z : List (Option Nat × Nat)} (hN : ∀ e ∈ Z, N ≤ e.2)
    (hZ : ∀ d tn, (some d, tn) ∈ Z → d < N) {u u' : Nat → Nat} {raw : Blob} {rqs : List Req}
    (B : ThreadBlk N Z u u' raw rqs) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m m' : Regs) (j : Jmp)
    (hj : ∀ r ∈ j.args.filterMap id, r < N) (h : TRel N Z m m') :
    ORel (TRel N Z) (fun j' => ∀ r ∈ j'.args.filterMap id, r < N)
      (blockStep O scry (renBlob u raw) rqs st m tr j) (blockStep O scry (renBlob u' raw) rqs st m' tr j) := by
  have hdN : ∀ p ∈ raw.body, ∀ x, Opt.aliasDst p = some x → u x < N := fun p hp x hx =>
    (B.use x (Or.inl (List.mem_flatMap.2 ⟨p, hp, aliasDst_mem hx⟩))).1
  have h1 : ORel (fun x x' => Agree N x x' ∧ True) (fun j' => j' ∈ Opt.getJmps (renBlob u raw).fin)
      (blockStep O scry (renBlob u raw) rqs st m tr j) (blockStep O scry (renBlob u raw) rqs st m' tr j) :=
    blockStep_pre (Stable.true N) O scry (renBlob u raw) []
      (fun p hp => by
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        exact (B.par p0 hp0).2.1)
      (fun p hp x hx => by
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        rw [poleRegs_renPole] at hx
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
        exact (B.use x0 (Or.inl (List.mem_flatMap.2 ⟨p0, hp0, hx0⟩))).1)
      (fun x hx => by
        have hx' : x ∈ Opt.finRegs (renFin u raw.fin) := hx
        rw [finRegs_renFin] at hx'
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx'
        exact (B.use x0 (Or.inr hx0)).1)
      rqs rqs st tr m m' j hj h.1 trivial
      (fun a a' hA _ => entryRel_nil O scry st tr _ a' rqs (FRel.fills rqs hA))
  have h2 : blockStep O scry (renBlob u raw) rqs st m' tr j = blockStep O scry (renBlob u' raw) rqs st m' tr j :=
    blockStep_ren2 (fun x hx => (B.par x hx).1) (fun p hp d hd => (B.dst p hp d hd).1) B.jmp
      (fun x hx => by
        obtain ⟨hxN, hx' | hx'⟩ := B.use x hx
        · exact Or.inl hx'
        · refine Or.inr ⟨?_, ?_⟩
          · rw [h.2 _ _ hx', h.1 _ hxN]
          · intro y hy
            rcases hy with rfl | rfl
            · refine ⟨fun hc => ?_, fun q hq hc => ((B.rq q hq _ hc).2 _ _ hx') rfl,
                fun p hp d hd => (B.dst p hp d hd).2 _ _ hx'⟩
              obtain ⟨p0, hp0, e⟩ := List.mem_map.1 hc
              exact (B.par p0 hp0).2.2 _ _ hx' e
            · have htn := hN _ hx'
              refine ⟨fun hc => ?_, fun q hq hc => ?_, fun p hp d hd e => ?_⟩
              · obtain ⟨p0, hp0, e⟩ := List.mem_map.1 hc
                have := (B.par p0 hp0).2.1
                omega
              · have := (B.rq q hq _ hc).1
                omega
              · have := hdN p hp d hd
                omega)
      O scry st tr j
  rw [h2] at h1
  refine ORel.mono (fun _ _ hR => hR) (fun j' hj' r hr => ?_) (h1.both fun st1 a tr1 j1 st1' a' tr1' j1' ha ha' hR =>
    (⟨hR.1, fun d tn hm => ?_⟩ : TRel N Z a a'))
  · have hj2 : j' ∈ Opt.getJmps (renFin u raw.fin) := hj'
    have hr' := jmpRegs_finRegs hj2 r hr
    rw [finRegs_renFin] at hr'
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hr'
    exact (B.use x0 (Or.inr hx0)).1
  · have htn := hN _ hm
    have k1 : HoonMap.get a' tn = HoonMap.get m' tn := blockStep_keep
      (⟨fun hc => by
          obtain ⟨p0, hp0, e⟩ := List.mem_map.1 hc
          have := (B.par p0 hp0).2.1
          have := (B.par p0 hp0).1
          omega,
        fun hc => by
          obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hc
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          rw [aliasDst_renPole] at hd
          cases hd0 : Opt.aliasDst p0 with
          | none => rw [hd0] at hd; cases hd
          | some x =>
            rw [hd0] at hd
            have e : u' x = tn := by simpa using hd
            have := hdN p0 hp0 x hd0
            have := (B.dst p0 hp0 x hd0).1
            omega⟩ : Keeps tn (renBlob u' raw))
      (fun q hq hc => by have := (B.rq q hq _ hc).1; omega) ha'
    have k2 : HoonMap.get a d = HoonMap.get m d := blockStep_keep
      (⟨fun hc => by
          obtain ⟨p0, hp0, e⟩ := List.mem_map.1 hc
          exact (B.par p0 hp0).2.2 _ _ hm e,
        fun hc => by
          obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hc
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          rw [aliasDst_renPole] at hd
          cases hd0 : Opt.aliasDst p0 with
          | none => rw [hd0] at hd; cases hd
          | some x =>
            rw [hd0] at hd
            have e : u x = d := by simpa using hd
            exact (B.dst p0 hp0 x hd0).2 _ _ hm e⟩ : Keeps d (renBlob u raw))
      (fun q hq hc => ((B.rq q hq _ hc).2 _ _ hm) rfl) ha
    rw [k1, k2]
    exact h.2 d tn hm

/-! ## 3. The run of the threaded code -/

/-- A block without ops that hops. -/
theorem blockStep_hop (O : Oracle σ) (scry : Noun) (par : List Nat) (k : Jmp) (rqs : List Req) (st : σ)
    (m : Regs) (tr : Trace) (j : Jmp) :
    blockStep O scry ⟨par, [], Termin.hop k⟩ rqs st m tr j =
      (evalPass j.args par m).bind fun a =>
        match fills a rqs with
        | none => some (.inl (Tone.two tr, st))
        | some m2 => some (.inr (st, m2, tr, k)) := by
  rw [blockStep_rest]
  cases evalPass j.args par m with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    unfold blockRest fills
    cases List.foldlM fillReq a rqs <;> rfl

/-- **The run of the threaded code from a block of the spine is the run of the code before.**

`bl` is the code before and `bl'` the threaded code, under the same requests.  `M` is the spine, with the end
block `E` in it; `J` is the join and `t` its target; `V` is a set of blocks that the run after the join stays in.
`Z` lists the new parameters of the join with what `E` passes; `a0` and `par0` are the old arguments and
parameters.

* A block of the spine other than `E` is the same in the two codes, and it keeps `I1` and stays in the spine.
* At `E`, `I1` gives after the requests that every register passed is written, and after the old pass `I2`.
* A block of `V` is one raw block in two readings (`ThreadBlk`) or is missing in both codes, and it keeps `I2`
  and stays in `V`. -/
theorem runFrom_thread {N : Nat} {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq : List Req}
    (M V : Nat → Prop) (E J t : Nat) (Z : List (Option Nat × Nat)) (a0 : List (Option Nat)) (par0 : List Nat)
    (I1 I2 : Nat → Regs → Prop)
    (hN : ∀ e ∈ Z, N ≤ e.2) (hnd : (Z.map (·.2)).Nodup) (hZ : ∀ d tn, (some d, tn) ∈ Z → d < N ∧ d ∉ par0)
    (ha0 : ∀ r ∈ a0.filterMap id, r < N) (hp0 : ∀ p ∈ par0, p < N)
    (hM : ∀ x, M x → x ≠ E → HoonMap.get bl' x = HoonMap.get bl x)
    (hI1 : ∀ x b, M x → x ≠ E → HoonMap.get bl x = some b → ∀ (st : σ) m tr j st' m' tr' j', j.there = x →
      I1 x m → blockStep O scry b (rq.filter (·.o == x)) st m tr j = some (.inr (st', m', tr', j')) →
      M j'.there ∧ I1 j'.there m')
    (hE : HoonMap.get bl E = some ⟨[], [], Termin.hop ⟨a0, J⟩⟩)
    (hE' : HoonMap.get bl' E = some ⟨[], [], Termin.hop ⟨Z.map (·.1) ++ a0, J⟩⟩)
    (hIE : ∀ m (j : Jmp) a m2, j.there = E → I1 E m → evalPass j.args [] m = some a →
      fills a (rq.filter (·.o == E)) = some m2 →
      (∀ d tn, (some d, tn) ∈ Z → (HoonMap.get m2 d).isSome = true) ∧
        ∀ aJ, evalPass a0 par0 m2 = some aJ → I2 t aJ)
    (hJ : HoonMap.get bl J = some ⟨par0, [], Termin.hop ⟨[], t⟩⟩)
    (hJ' : HoonMap.get bl' J = some ⟨Z.map (·.2) ++ par0, [], Termin.hop ⟨[], t⟩⟩)
    (hrqJ : rq.filter (·.o == J) = []) (hVt : V t)
    (hV : ∀ x, V x → (HoonMap.get bl x = none ∧ HoonMap.get bl' x = none) ∨
      ∃ (raw : Blob) (u u' : Nat → Nat), HoonMap.get bl x = some (renBlob u raw) ∧
        HoonMap.get bl' x = some (renBlob u' raw) ∧ ThreadBlk N Z u u' raw (rq.filter (·.o == x)))
    (hI2 : ∀ x b, V x → HoonMap.get bl x = some b → ∀ (st : σ) m tr j st' m' tr' j', j.there = x →
      I2 x m → blockStep O scry b (rq.filter (·.o == x)) st m tr j = some (.inr (st', m', tr', j')) →
      V j'.there ∧ I2 j'.there m')
    (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (hj : M j.there) (hm : I1 j.there m) :
    runFrom O bl' rq scry st m tr j = runFrom O bl rq scry st m tr j := by
  symm
  refine runFrom_sim2 (fun x i x' i' =>
    (x = x' ∧ i = i' ∧ M i.there ∧ I1 i.there x) ∨
    (x = x' ∧ i = ⟨a0, J⟩ ∧ i' = ⟨Z.map (·.1) ++ a0, J⟩ ∧
      (∀ d tn, (some d, tn) ∈ Z → (HoonMap.get x d).isSome = true) ∧
      ∀ aJ, evalPass a0 par0 x = some aJ → I2 t aJ) ∨
    (i = i' ∧ V i.there ∧ TRel N Z x x' ∧ I2 i.there x ∧ ∀ r ∈ i.args.filterMap id, r < N))
    ?_ st m m tr j j (Or.inl ⟨rfl, rfl, hj, hm⟩)
  intro x i x' i' hQ s1 t1
  rcases hQ with ⟨rfl, rfl, hMj, hI⟩ | ⟨rfl, rfl, rfl, hpres, hnext⟩ | ⟨rfl, hVj, hT, hI, hargs⟩
  · by_cases hjE : i.there = E
    · rw [hjE, hE, hE']
      simp only [Option.bind_some]
      rw [blockStep_hop, blockStep_hop]
      cases e1 : evalPass i.args [] x with
      | none => trivial
      | some a =>
        simp only [Option.bind_some]
        cases e2 : fills a (rq.filter (·.o == E)) with
        | none => exact rfl
        | some m2 =>
          have hh := hIE x i a m2 hjE (hjE ▸ hI) e1 e2
          exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, hh.1, hh.2⟩)⟩
    · rw [hM _ hMj hjE]
      cases hb : HoonMap.get bl i.there with
      | none => trivial
      | some b =>
        simp only [Option.bind_some]
        cases hx : blockStep O scry b (rq.filter (·.o == i.there)) s1 x t1 i with
        | none => trivial
        | some y =>
          cases y with
          | inl r => exact rfl
          | inr y =>
            obtain ⟨st1, m1, tr1, j1⟩ := y
            exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, hI1 _ b hMj hjE hb s1 x t1 i st1 m1 tr1 j1 rfl hI hx⟩⟩
  · simp only [hJ, hJ', hrqJ, Option.bind_some, blockStep_hop]
    have hp := evalPass_thread Z a0 par0 x x (Agree.refl N x) hN
      (fun d tn h => ⟨(hZ d tn h).1, (hZ d tn h).2, hpres d tn h⟩) hnd ha0 hp0
    revert hp
    cases e1 : evalPass a0 par0 x with
    | none =>
      cases evalPass (Z.map (·.1) ++ a0) (Z.map (·.2) ++ par0) x with
      | none => intro _; trivial
      | some a' => intro hp; exact hp.elim
    | some a =>
      cases evalPass (Z.map (·.1) ++ a0) (Z.map (·.2) ++ par0) x with
      | none => intro hp; exact hp.elim
      | some a' =>
        intro hp
        exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, hVt, hp, hnext a e1, by simp⟩)⟩
  · rcases hV _ hVj with ⟨hb, hb'⟩ | ⟨raw, u, u', hb, hb', hB⟩
    · rw [hb, hb']
      trivial
    rw [hb, hb']
    simp only [Option.bind_some]
    have h3 := blockStep_thread hN (fun d tn h => (hZ d tn h).1) hB O scry s1 t1 x x' i hargs hT
    revert h3
    cases hx : blockStep O scry (renBlob u raw) (rq.filter (·.o == i.there)) s1 x t1 i with
    | none =>
      cases blockStep O scry (renBlob u' raw) (rq.filter (·.o == i.there)) s1 x' t1 i with
      | none => intro _; trivial
      | some y => intro h3; exact h3.elim
    | some y0 =>
      cases blockStep O scry (renBlob u' raw) (rq.filter (·.o == i.there)) s1 x' t1 i with
      | none => intro h3; exact h3.elim
      | some y =>
        cases y0 with
        | inl r =>
          cases y with
          | inl r' => intro h3; exact h3
          | inr y => intro h3; exact h3.elim
        | inr y0 =>
          cases y with
          | inl r' => intro h3; exact h3.elim
          | inr y =>
            obtain ⟨st1, a, tr1, j1⟩ := y0
            obtain ⟨st1', a', tr1', j1'⟩ := y
            intro h3
            obtain ⟨rfl, rfl, rfl, hR, hJa⟩ := h3
            have hh := hI2 _ _ hVj hb s1 x t1 i _ _ _ _ rfl hI hx
            exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, hh.1, hR, hh.2, hJa⟩)⟩

end Formalization.SkaModel.RunSpec
