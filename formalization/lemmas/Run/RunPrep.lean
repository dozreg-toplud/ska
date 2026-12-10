import lemmas.Run.RunSim
import lemmas.Run.RunLaw

/-! # Ops put in front of blocks against requests (track RN1, 2026-12-10)

An arm that meets a need by code (`+mede`, `+kern`, `+copy`) puts ops in front of the lazy blocks of the need
(`+add-ops`).  The law of such an arm is one equation: the new code does without the requests of the need what
the old code does with them.  This file has the part that the arms share.

* `OpsSem N K L`: the ops `K` do to a store what the requests `L` do, on stores that agree below `N` (a request
  that cannot be honoured is a crash of `K`).  `OpsSem.append`: two lists of ops for two lists of requests apart
  in their registers.  `entryRel_of_sem`: the entry of a block, with other requests `M` on both sides.
* `runFrom_prep`: **the run of a code with the ops `K o` in front of each block `o` of a closed set**, against the
  run of the code without them, when the entries are related at every block of the set.
* `Prep K g g'`: the state `g'` is `g` with the ops `K o` in front of block `o`, and more registers.
  `Prep.refl`, `Prep.trans`, `prep_addOps` (`+add-ops`), `unpM_prep` (the open code of such a state).
* `RegsBelow`, `unpM_regs`: the blocks of the open code of a state with `StOK` name registers below `re-gen`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Registers and jumps of a renamed block -/

theorem poleRegs_renPole (u : Nat → Nat) (p : Pole) : Opt.poleRegs (renPole u p) = (Opt.poleRegs p).map u := by
  cases p <;> simp [renPole, Opt.poleRegs]

theorem jmpRegs_renJmp (u : Nat → Nat) (j : Jmp) : Opt.jmpRegs (renJmp u j) = (Opt.jmpRegs j).map u := by
  simp only [Opt.jmpRegs, renJmp]
  induction j.args with
  | nil => rfl
  | cons a t ih => cases a <;> simp [List.filterMap_cons, ih]

theorem finRegs_renFin (u : Nat → Nat) (f : Termin) : Opt.finRegs (renFin u f) = (Opt.finRegs f).map u := by
  cases f <;> simp [renFin, Opt.finRegs, jmpRegs_renJmp]

theorem finTargets_getJmps (f : Termin) : finTargets f = (Opt.getJmps f).map (·.there) := by
  cases f <;> rfl

theorem jmpRegs_finRegs {f : Termin} {j : Jmp} (hj : j ∈ Opt.getJmps f) : ∀ r ∈ Opt.jmpRegs j, r ∈ Opt.finRegs f := by
  intro r hr
  cases f <;> simp only [Opt.getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj <;>
    first
    | (rcases hj with rfl | rfl <;> simp [Opt.finRegs, hr])
    | (subst hj; simpa [Opt.finRegs] using hr)
    | exact hj.elim

theorem map_fix {u : Nat → Nat} : ∀ {v : List Nat}, (∀ x ∈ v, u x = x) → v.map u = v
  | [], _ => rfl
  | a :: t, h => by
    rw [List.map_cons, h a (by simp), map_fix (fun x hx => h x (by simp [hx]))]

theorem renPole_id (u : Nat → Nat) (p : Pole) (h : ∀ x ∈ Opt.poleRegs p, u x = x) : renPole u p = p := by
  cases p <;> simp only [renPole] <;>
    repeat (first
      | rfl
      | rw [h _ (by simp [Opt.poleRegs])]
      | rw [map_fix (fun x hx => h x (by simp [Opt.poleRegs, hx]))])

/-- A block names registers below `N` only. -/
structure RegsBelow (N : Nat) (b : Blob) : Prop where
  par : ∀ p ∈ b.par, p < N
  body : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N
  fin : ∀ x ∈ Opt.finRegs b.fin, x < N

theorem unproxy_lt {s : GenSf TM} (h : StOK s) {x : Nat} (hx : x < s.g.re) : unproxy s.g.cond x < s.g.re := by
  unfold unproxy
  cases e : HoonMap.get s.g.cond x with
  | none => exact hx
  | some v => exact (h.cond x v e).2

/-- **The blocks of the open code of a state name registers below `re-gen`.** -/
theorem unpM_regs {s : GenSf TM} (h : StOK s) {o : Nat} {b : Blob} (hb : HoonMap.get (unpM s.g) o = some b) :
    RegsBelow s.g.re b := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [renBlob, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact unproxy_lt h (h.defs o b0 hg x (by simp [hx]))
    · intro p hp x hx
      simp only [renBlob, List.mem_map] at hp
      obtain ⟨p0, hp0, rfl⟩ := hp
      rw [poleRegs_renPole] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact unproxy_lt h (h.uses o b0 hg y (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl ⟨p0, hp0, hy⟩))
    · intro x hx
      simp only [renBlob] at hx
      rw [finRegs_renFin] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact unproxy_lt h (h.uses o b0 hg y (by simp [hy]))

/-! ## 2. Ops that do what requests do -/

/-- The ops `K` do to a store what the requests `L` do: where `L` cannot be honoured `K` crashes with the trace,
and where `L` gives a store `K` gives one that agrees with it below `N`.  The two start from stores that agree
below `N`. -/
def OpsSem (N : Nat) (K : List Pole) (L : List Req) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m m' : Regs), Agree N m m' →
    match fills m L with
    | none => ∃ m3', runOps O scry st m' tr K = some (Tone.two tr, m3', tr, st)
    | some m2 => ∃ m3', runOps O scry st m' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3'

theorem OpsSem.nil (N : Nat) : OpsSem N [] [] := fun _ _ _ _ _ _ h => ⟨_, rfl, h⟩

/-- **Two lists of ops for two lists of requests apart in their registers**: the ops put later run first. -/
theorem OpsSem.append {N : Nat} {K1 K2 : List Pole} {L1 L2 : List Req} (h1 : OpsSem N K1 L1)
    (h2 : OpsSem N K2 L2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) :
    OpsSem N (K2 ++ K1) (L1 ++ L2) := by
  intro σ O scry st tr m m' hA
  rw [fills_swap L1 L2 m hap, fills_append, runOps_append]
  have a := h2 O scry st tr m m' hA
  cases e2 : fills m L2 with
  | none =>
    rw [e2] at a
    obtain ⟨m3', hk⟩ := a
    exact ⟨m3', by rw [hk]; rfl⟩
  | some m2 =>
    rw [e2] at a
    obtain ⟨m3', hk, hA2⟩ := a
    rw [hk]
    simp only [Option.bind_some]
    exact h1 O scry st tr m2 m3' hA2

/-- The entry of a block from `OpsSem`: the reference side honours `M` then `L`, the code side honours `M` and
runs `K`. -/
theorem entryRel_of_sem {N : Nat} {K : List Pole} {L : List Req} (h : OpsSem N K L) (O : Oracle σ) (scry : Noun)
    (st : σ) (tr : Trace) (rqs M : List Req) (a a' : Regs) (hA : Agree N a a')
    (hrq : fills a rqs = fills a (M ++ L)) :
    EntryRel O scry N (fun _ => True) K st tr (fills a rqs) a' M := by
  unfold EntryRel
  rw [hrq, fills_append]
  have hM := fills_agree M a a' hA
  cases e1 : fills a M with
  | none =>
    cases e2 : fills a' M with
    | none => exact Or.inl rfl
    | some y => rw [e1, e2] at hM; exact hM.elim
  | some x =>
    cases e2 : fills a' M with
    | none => rw [e1, e2] at hM; exact hM.elim
    | some y =>
      rw [e1, e2] at hM
      have hk := h O scry st tr x y hM
      simp only [Option.bind_some]
      cases e3 : fills x L with
      | none =>
        rw [e3] at hk
        obtain ⟨m3', hk⟩ := hk
        exact Or.inr ⟨y, m3', rfl, hk⟩
      | some m2 =>
        rw [e3] at hk
        obtain ⟨m3', hk, hA3⟩ := hk
        exact ⟨y, m3', rfl, hk, hA3, trivial⟩

/-! ## 3. The run of a code with ops in front of its blocks -/

/-- **The run of a code with the ops `K o` in front of each block `o` of a closed set `C`**, on a store that
agrees below `N` with the store of the run of the code without them: the same run, when the blocks of `C` name
registers below `N` and at each of them the entry of the one side is the entry of the other (`EntryRel`). -/
theorem runFrom_prep {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} (K : Nat → List Pole) {rq rq' : List Req}
    (hbl : ∀ o, C o → HoonMap.get bl' o = (HoonMap.get bl o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hreg : ∀ o b, C o → HoonMap.get bl o = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ o, C o → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P (K o) st tr (fills a (rq.filter (·.o == o))) a' (rq'.filter (·.o == o)))
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hj : C j.there) (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (hA : Agree N m m') (hPm : P m') :
    runFrom O bl rq scry st m tr j = runFrom O bl' rq' scry st m' tr j := by
  refine runFrom_sim (fun j => C j.there ∧ ∀ r ∈ j.args.filterMap id, r < N) (fun a a' => Agree N a a' ∧ P a')
    ?_ st m m' tr j ⟨hj, hja⟩ ⟨hA, hPm⟩
  intro j hC st m m' tr hR
  rw [hbl _ hC.1]
  cases hb : HoonMap.get bl j.there with
  | none => trivial
  | some b =>
    obtain ⟨hrb, hcl⟩ := hreg _ b hC.1 hb
    simp only [Option.map_some, Option.bind_some]
    refine ORel.mono (fun _ _ h => h) (fun j' hj' => ⟨hcl j' hj', fun r hr => hrb.fin r (jmpRegs_finRegs hj' r hr)⟩)
      (blockStep_pre hP O scry b (K j.there) hrb.par hrb.body hrb.fin _ _ st tr m m' j hC.2 hR.1 hR.2
        (fun a a' hA' hP' => hE _ hC.1 st tr a a' hA' hP'))

/-! ## 4. States with ops in front of blocks -/

/-- The state `g'` is `g` with the ops `K o` in front of the body of each block `o`, and a counter of registers
that may have grown. -/
structure Prep (K : Nat → List Pole) (g g' : Gen TM) : Prop where
  blocks : ∀ o, HoonMap.get g'.blocks o = (HoonMap.get g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩
  rest : g' = { g with blocks := g'.blocks, re := g'.re }
  re_le : g.re ≤ g'.re

theorem Prep.refl (g : Gen TM) : Prep (fun _ => []) g g :=
  ⟨fun o => by cases HoonMap.get g.blocks o <;> rfl, rfl, Nat.le_refl _⟩

theorem Prep.trans {K1 K2 : Nat → List Pole} {g g' g'' : Gen TM} (h1 : Prep K1 g g') (h2 : Prep K2 g' g'') :
    Prep (fun o => K2 o ++ K1 o) g g'' := by
  refine ⟨fun o => ?_, ?_, Nat.le_trans h1.re_le h2.re_le⟩
  · rw [h2.blocks, h1.blocks]
    cases HoonMap.get g.blocks o with
    | none => rfl
    | some b => simp [List.append_assoc]
  · rw [h2.rest, h1.rest]

/-- A state with a greater counter of registers. -/
theorem Prep.re (g : Gen TM) (n : Nat) (h : g.re ≤ n) : Prep (fun _ => []) g { g with re := n } :=
  ⟨fun o => by show HoonMap.get g.blocks o = _; cases HoonMap.get g.blocks o <;> rfl, rfl, h⟩

/-- `+add-ops` in a state that emits code, at a block that is there. -/
theorem prep_addOps (g g' : Gen TM) (o : Nat) (ops : List Pole) (hd : g.drop = false)
    (h : addOps o ops g = some ((), g')) : Prep (fun x => if x = o then ops else []) g g' := by
  simp only [addOps, hd] at h
  cases hb : HoonMap.get g.blocks o with
  | none => rw [hb] at h; simp at h
  | some b =>
    rw [hb] at h
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
    subst h
    refine ⟨fun x => ?_, by cases g; simp only at hd; subst hd; rfl, Nat.le_refl _⟩
    simp only [HoonMap.get_put]
    by_cases hx : x = o
    · subst hx; simp [hb]
    · simp only [hx, if_false]
      cases HoonMap.get g.blocks x <;> rfl

/-- **The open code of a state with ops in front of its blocks**, when no register of the ops is a proxy. -/
theorem unpM_prep {K : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g')
    (hK : ∀ o, ∀ p ∈ K o, ∀ x ∈ Opt.poleRegs p, HoonMap.get g.cond x = none) (o : Nat) :
    HoonMap.get (unpM g') o = (HoonMap.get (unpM g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ := by
  have hc : g'.cond = g.cond := by rw [h.rest]
  rw [get_unpM, get_unpM, h.blocks, hc]
  cases HoonMap.get g.blocks o with
  | none => rfl
  | some b =>
    simp only [Option.map_some, renBlob, List.map_append, Option.some.injEq, Blob.mk.injEq, true_and, and_true]
    congr 1
    refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
    exact renPole_id _ p fun x hx => by simp [unproxy, hK o p hp x hx]

end Formalization.SkaModel.RunSpec
