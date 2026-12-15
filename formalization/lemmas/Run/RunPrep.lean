import lemmas.Run.RunSim
import lemmas.Run.RunLaw
import lemmas.Run.RunLook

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

theorem renPole_congr (u u' : Nat → Nat) (p : Pole) (h : ∀ x ∈ Opt.poleRegs p, u x = u' x) :
    renPole u p = renPole u' p := by
  cases p <;> simp only [renPole] <;>
    repeat (first
      | rfl
      | rw [h _ (by simp [Opt.poleRegs])]
      | rw [List.map_congr_left (fun x hx => h x (by simp [Opt.poleRegs, hx]))])

theorem renJmp_congr (u u' : Nat → Nat) (j : Jmp) (h : ∀ x ∈ Opt.jmpRegs j, u x = u' x) :
    renJmp u j = renJmp u' j := by
  simp only [renJmp, Jmp.mk.injEq, and_true]
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | none => rfl
  | some x => simp only [Option.map_some]; rw [h x (by simp only [Opt.jmpRegs, List.mem_filterMap]; exact ⟨_, ha, rfl⟩)]

theorem renFin_congr (u u' : Nat → Nat) (f : Termin) (h : ∀ x ∈ Opt.finRegs f, u x = u' x) :
    renFin u f = renFin u' f := by
  cases f <;> simp only [renFin] <;>
    repeat (first
      | rfl
      | rw [h _ (by simp [Opt.finRegs])]
      | rw [renJmp_congr u u' _ (fun x hx => h x (by simp [Opt.finRegs, hx]))]
      | rw [List.map_congr_left (fun x hx => h x (by simp [Opt.finRegs, hx]))])

/-- Two renamings that agree on the registers of a block rename it alike. -/
theorem renBlob_congr (u u' : Nat → Nat) (b : Blob) (hp : ∀ x ∈ b.par, u x = u' x)
    (hb : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, u x = u' x) (hf : ∀ x ∈ Opt.finRegs b.fin, u x = u' x) :
    renBlob u b = renBlob u' b := by
  simp only [renBlob]
  rw [List.map_congr_left hp, List.map_congr_left (fun p hp' => renPole_congr u u' p (hb p hp')),
    renFin_congr u u' b.fin hf]

theorem unproxy_congr {c c' : TM (Nat × List Nat)} {x : Nat} (h : HoonMap.get c' x = HoonMap.get c x) :
    unproxy c' x = unproxy c x := by
  unfold unproxy; rw [h]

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
below `N`; the store of `K` meets `P`, before and after. -/
def OpsSem (N : Nat) (P : Regs → Prop) (K : List Pole) (L : List Req) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m m' : Regs), Agree N m m' → P m' →
    match fills m L with
    | none => ∃ m3', runOps O scry st m' tr K = some (Tone.two tr, m3', tr, st)
    | some m2 => ∃ m3', runOps O scry st m' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' ∧ P m3'

theorem OpsSem.nil (N : Nat) (P : Regs → Prop) : OpsSem N P [] [] := fun _ _ _ _ _ _ h hp => ⟨_, rfl, h, hp⟩

/-- **Two lists of ops for two lists of requests apart in their registers**: the ops put later run first. -/
theorem OpsSem.append {N : Nat} {P : Regs → Prop} {K1 K2 : List Pole} {L1 L2 : List Req} (h1 : OpsSem N P K1 L1)
    (h2 : OpsSem N P K2 L2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) :
    OpsSem N P (K2 ++ K1) (L1 ++ L2) := by
  intro σ O scry st tr m m' hA hp
  rw [fills_swap L1 L2 m hap, fills_append, runOps_append]
  have a := h2 O scry st tr m m' hA hp
  cases e2 : fills m L2 with
  | none =>
    rw [e2] at a
    obtain ⟨m3', hk⟩ := a
    exact ⟨m3', by rw [hk]; rfl⟩
  | some m2 =>
    rw [e2] at a
    obtain ⟨m3', hk, hA2, hp2⟩ := a
    rw [hk]
    simp only [Option.bind_some]
    exact h1 O scry st tr m2 m3' hA2 hp2

/-- The entry of a block from `OpsSem`: the reference side honours `M` then `L`, the code side honours `M'` (which
does what `M` does, and gives a store that meets `P`) and runs `K`. -/
theorem entryRel_of_sem {N : Nat} {P : Regs → Prop} {K : List Pole} {L : List Req} (h : OpsSem N P K L)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (rqs M M' : List Req) (a a' : Regs)
    (hM : FRel N (fills a M) (fills a' M')) (hPM : ∀ y, fills a' M' = some y → P y)
    (hrq : fills a rqs = fills a (M ++ L)) :
    EntryRel O scry N P K st tr (fills a rqs) a' M' := by
  unfold EntryRel
  rw [hrq, fills_append]
  cases e1 : fills a M with
  | none =>
    rw [e1] at hM
    exact Or.inl (FRel.none_left hM)
  | some x =>
    cases e2 : fills a' M' with
    | none => rw [e1, e2] at hM; exact hM.elim
    | some y =>
      rw [e1, e2] at hM
      have hk := h O scry st tr x y hM (hPM y e2)
      simp only [Option.bind_some]
      cases e3 : fills x L with
      | none =>
        rw [e3] at hk
        obtain ⟨m3', hk⟩ := hk
        exact Or.inr ⟨y, m3', rfl, hk⟩
      | some m2 =>
        rw [e3] at hk
        obtain ⟨m3', hk, hA3, hp3⟩ := hk
        exact ⟨y, m3', rfl, hk, hA3, hp3⟩

/-- Requests honoured on two stores that agree below `N`: both fail, or both give stores that agree below `N`. -/
theorem FRel.fills {N : Nat} (l : List Req) {m m' : Regs} (h : Agree N m m') :
    FRel N (RunSpec.fills m l) (RunSpec.fills m' l) := by
  have := fills_agree l m m' h
  cases e1 : RunSpec.fills m l <;> cases e2 : RunSpec.fills m' l <;> rw [e1, e2] at this <;> exact this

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

/-- The same ops in front of the same blocks, whatever the proxies. -/
theorem Prep.recond {K : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') (c : TM (Nat × List Nat)) :
    Prep K { g with cond := c } { g' with cond := c } :=
  ⟨h.blocks, congrArg (fun x : Gen TM => { x with cond := c }) h.rest, h.re_le⟩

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

/-! ## 5. The first block -/

/-- **From a block `t` on, a code with ops in front of its blocks against the code without them**, when the entry
of `t` on the one side is its entry on the other from a store `a1'` (`EntryRel`), and so at every block of a
closed set that holds what `t` jumps to.  The store `a1'` need not meet `P`: the entry of `t` gives it. -/
theorem runFrom_tail_prep {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob}
    (K : Nat → List Pole) {rq rq' : List Req} (t : Nat) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (st : σ) (m a1' : Regs) (tr : Trace)
    (hE2 : EntryRel O scry N P (K t) st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
    runFrom O bl rq scry st m tr ⟨[], t⟩ = runFrom O bl' rq' scry st a1' tr ⟨[], t⟩ := by
  refine runFrom_step_rel (R := fun a a' => Agree N a a' ∧ P a') (J := fun j => j ∈ Opt.getJmps bt.fin)
    (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_
  · rw [blockStep_nopar O scry _ hpar, blockStep_nopar O scry ⟨bt.par, K t ++ bt.body, bt.fin⟩ hpar]
    exact blockRest_pre hP O scry bt (K t) hrt.body hrt.fin _ _ st tr m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runFrom_prep hP C K hbl hreg hE st1 a a' tr1 j1 (hsucc j1 hJ)
      (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 hR.2

/-- **A new block with ops in front of a code with ops in front of its blocks.**  The code side `bl'` enters at
the new block `o`, which is `[~ K_o %hop t]`; the reference side `bl` enters at `t`.  `X` is what a first part of
the requests of the reference side at `t` gives: the block `o` does it (`hT1`).  The block `t` of the code side
does the rest (`hT2`).  From there on the two codes are as in `runFrom_prep`, on a set `C` closed under the jumps
that holds what `t` jumps to. -/
theorem runFrom_hop_prep {N : Nat} (C : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    (K : Nat → List Pole) {rq rq' : List Req} (o t : Nat) (Ko : List Pole) (bt : Blob)
    (ho : HoonMap.get bl' o = some ⟨[], Ko, Termin.hop ⟨[], t⟩⟩)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' →
      EntryRel O scry N (fun _ => True) (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (st : σ) (m : Regs) (tr : Trace) (X : Option Regs)
    (hT1 : EntryRel O scry N (fun _ => True) Ko st tr X m (rq'.filter (·.o == o)))
    (hT2 : match X with
      | none => fills m (rq.filter (·.o == t)) = none
      | some a1 => ∀ a1', Agree N a1 a1' →
          EntryRel O scry N (fun _ => True) (K t) st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
    runFrom O bl' rq' scry st m tr ⟨[], o⟩ = runFrom O bl rq scry st m tr ⟨[], t⟩ := by
  have hL : runFrom O bl' rq' scry st m tr ⟨[], o⟩ =
      match fills m (rq'.filter (·.o == o)) with
      | none => some (Tone.two tr, st)
      | some m0 => (runOps O scry st m0 tr Ko).bind fun x =>
          match x.1 with
          | Tone.zero _ => runFrom O bl' rq' scry x.2.2.2 x.2.1 x.2.2.1 ⟨[], t⟩
          | _ => some (x.1, x.2.2.2) := by
    rw [runFrom_eq]
    show (HoonMap.get bl' o).bind _ = _
    rw [ho]
    simp only [Option.bind_some]
    rw [blockStep_nopar O scry _ rfl]
    unfold blockRest fills
    cases List.foldlM fillReq m (rq'.filter (·.o == o)) with
    | none => rfl
    | some m0 =>
      simp only
      cases runOps O scry st m0 tr Ko with
      | none => rfl
      | some x =>
        obtain ⟨ton, a, tr1, st1⟩ := x
        cases ton <;> rfl
  have hRcrash : fills m (rq.filter (·.o == t)) = none → runFrom O bl rq scry st m tr ⟨[], t⟩ = some (Tone.two tr, st) := by
    intro hf
    rw [runFrom_eq]
    show (HoonMap.get bl t).bind _ = _
    rw [hbt]
    simp only [Option.bind_some]
    rw [blockStep_nopar O scry _ hpar]
    unfold blockRest
    unfold fills at hf
    rw [hf]; rfl
  rw [hL]
  unfold EntryRel at hT1
  revert hT1 hT2
  cases X with
  | none =>
    intro hT1 hT2
    have hT2' : fills m (rq.filter (·.o == t)) = none := hT2
    rw [hRcrash hT2']
    rcases hT1 with h1 | ⟨m0, m1, h1, h2⟩
    · rw [h1]
    · rw [h1]; simp only [h2, Option.bind_some]
  | some a1 =>
    intro hT1 hT2
    obtain ⟨m0, m1, h1, h2, hA, _⟩ := hT1
    rw [h1]
    simp only [h2, Option.bind_some]
    exact (runFrom_tail_prep (Stable.true N) C K t bt hbt hpar hbt' hrt hsucc hbl hreg
      (fun x hx st tr a a' hA' _ => hE x hx st tr a a' hA') st m m1 tr (hT2 m1 hA)).symm

/-! ## 6. `StOK` of a state with ops in front of blocks -/

theorem aliasDst_mem {p : Pole} {d : Nat} (h : Opt.aliasDst p = some d) : d ∈ Opt.poleRegs p := by
  cases p <;> simp [Opt.aliasDst] at h <;> subst h <;> simp [Opt.poleRegs]

/-- `StOK` of a state with ops in front of its blocks, when the ops name registers below the new `re-gen`. -/
theorem StOK_prep {s : GenSf TM} (h : StOK s) {K : Nat → List Pole} {g' : Gen TM} (hp : Prep K s.g g')
    (hK : ∀ o, ∀ p ∈ K o, ∀ x ∈ Opt.poleRegs p, x < g'.re) : StOK ⟨g', s.soft, s.sofp⟩ := by
  have hrest := hp.rest
  have hbo : g'.bo = s.g.bo := by rw [hrest]
  have hdrop : g'.drop = s.g.drop := by rw [hrest]
  have hcond : g'.cond = s.g.cond := by rw [hrest]
  have hblk : ∀ o b', HoonMap.get g'.blocks o = some b' →
      ∃ b, HoonMap.get s.g.blocks o = some b ∧ b' = ⟨b.par, K o ++ b.body, b.fin⟩ := by
    intro o b' hb'
    rw [hp.blocks] at hb'
    cases hb : HoonMap.get s.g.blocks o with
    | none => rw [hb] at hb'; cases hb'
    | some b => rw [hb] at hb'; exact ⟨b, rfl, (Option.some.inj hb').symm⟩
  obtain ⟨rank, hrank⟩ := h.acyc
  refine ⟨by show g'.drop = false; rw [hdrop]; exact h.nodrop, ?_, ⟨rank, ?_⟩, ?_, ?_, ?_, h.sofp⟩
  · intro o b' hb'
    obtain ⟨b, hb, rfl⟩ := hblk o b' hb'
    show o < g'.bo ∧ _
    rw [hbo]; exact h.lab o b hb
  · intro o b' hb'
    obtain ⟨b, hb, rfl⟩ := hblk o b' hb'
    exact hrank o b hb
  · intro o b' hb' x hx
    obtain ⟨b, hb, rfl⟩ := hblk o b' hb'
    show x < g'.re
    simp only [Opt.blockDefs, List.filterMap_append, List.mem_append, List.mem_filterMap] at hx
    rcases hx with hx | hx | ⟨p, hpK, hd⟩ | ⟨p, hpb, hd⟩
    · exact Nat.lt_of_lt_of_le (h.defs o b hb x (by simp [hx])) hp.re_le
    · exact Nat.lt_of_lt_of_le (h.defs o b hb x (by simp [hx])) hp.re_le
    · exact hK o p hpK x (aliasDst_mem hd)
    · exact Nat.lt_of_lt_of_le (h.defs o b hb x (by
        simp only [Opt.blockDefs, List.mem_append, List.mem_filterMap]; exact Or.inr (Or.inr ⟨p, hpb, hd⟩))) hp.re_le
  · intro k e hk
    show k < g'.re ∧ e.1 < g'.re
    rw [show g'.cond = s.g.cond from hcond] at hk
    exact ⟨Nat.lt_of_lt_of_le (h.cond k e hk).1 hp.re_le, Nat.lt_of_lt_of_le (h.cond k e hk).2 hp.re_le⟩
  · intro o b' hb' x hx
    obtain ⟨b, hb, rfl⟩ := hblk o b' hb'
    show x < g'.re
    simp only [List.flatMap_append, List.mem_append, List.mem_flatMap] at hx
    rcases hx with (⟨p, hpK, hx⟩ | ⟨p, hpb, hx⟩) | hx
    · exact hK o p hpK x hx
    · exact Nat.lt_of_lt_of_le (h.uses o b hb x (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl ⟨p, hpb, hx⟩)) hp.re_le
    · exact Nat.lt_of_lt_of_le (h.uses o b hb x (by simp [hx])) hp.re_le

end Formalization.SkaModel.RunSpec
