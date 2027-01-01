import proofs.Sound.Run.RunSim
import proofs.Sound.Run.RunLaw
import proofs.Sound.Run.RunLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Ops put in front of blocks against requests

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
  endsPlain K = true ∧ ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m m' : Regs), Agree N m m' → P m' →
    match fills m L with
    | none => ∃ m3', runOps O scry st m' tr K = some (Tone.two tr, m3', tr, st)
    | some m2 => ∃ m3', runOps O scry st m' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' ∧ P m3'

theorem OpsSem.nil (N : Nat) (P : Regs → Prop) : OpsSem N P [] [] :=
  ⟨rfl, fun O scry st tr _ _ h hp => ⟨_, runOps_nil O scry st _ tr, h, hp⟩⟩

/-- The ops of `OpsSem` do not end in a `%cal`, a `%caf` or a `%rtl`. -/
theorem OpsSem.plain {N : Nat} {P : Regs → Prop} {K : List Pole} {L : List Req} (h : OpsSem N P K L) :
    endsPlain K = true := h.1

/-- Two lists of ops that do not end in a call, one after the other. -/
theorem endsPlain_app {K1 K2 : List Pole} (h1 : endsPlain K1 = true) (h2 : endsPlain K2 = true) :
    endsPlain (K2 ++ K1) = true := by
  cases K1 with
  | nil => simpa using h2
  | cons p K1 => rw [endsPlain_append K2 (by simp)]; exact h1

/-- Ops none of which is a `%cal`, a `%caf` or a `%rtl`: what `+add-ops` puts in front of a block (moves, conses,
reads of a head or a tail, checks). -/
def PlainOps (K : List Pole) : Prop := ∀ p ∈ K, p.opensParts = false

theorem PlainOps.nil : PlainOps [] := fun _ h => nomatch h

theorem PlainOps.cons {p : Pole} {K : List Pole} (hp : p.opensParts = false) (h : PlainOps K) : PlainOps (p :: K) := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hp
  · exact h q hq

theorem PlainOps.append {K L : List Pole} (h1 : PlainOps K) (h2 : PlainOps L) : PlainOps (K ++ L) := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact h1 q hq
  · exact h2 q hq

theorem PlainOps.left {K L : List Pole} (h : PlainOps (K ++ L)) : PlainOps K :=
  fun q hq => h q (List.mem_append_left _ hq)

theorem PlainOps.right {K L : List Pole} (h : PlainOps (K ++ L)) : PlainOps L :=
  fun q hq => h q (List.mem_append_right _ hq)

theorem PlainOps.map {α : Type} (f : α → Pole) (l : List α) (h : ∀ x ∈ l, (f x).opensParts = false) :
    PlainOps (l.map f) := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  exact h x hx

theorem PlainOps.flatMap {α : Type} (f : α → List Pole) (l : List α) (h : ∀ x ∈ l, PlainOps (f x)) :
    PlainOps (l.flatMap f) := by
  intro q hq
  obtain ⟨x, hx, hq⟩ := List.mem_flatMap.1 hq
  exact h x hx q hq

/-- Plain ops do not end in a call. -/
theorem PlainOps.ends : ∀ {K : List Pole}, PlainOps K → endsPlain K = true
  | [], _ => rfl
  | [p], h => by
    show (!p.opensParts) = true
    rw [h p List.mem_cons_self]; rfl
  | _ :: q :: l, h => PlainOps.ends (K := q :: l) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Plain ops do not begin with a `%rtl`. -/
theorem PlainOps.head : ∀ {K : List Pole}, PlainOps K → rtlHead K = false
  | [], _ => rfl
  | p :: _, h => by
    have := h p List.mem_cons_self
    simp only [Pole.opensParts, Bool.or_eq_false_iff] at this
    exact this.1

/-- Plain ops in front of a body that does not begin with a `%rtl`. -/
theorem PlainOps.head_append {K body : List Pole} (h : PlainOps K) (hb : rtlHead body = false) :
    rtlHead (K ++ body) = false := by
  cases K with
  | nil => exact hb
  | cons p K => exact PlainOps.head (K := [p]) (fun q hq => h q (by
      rw [List.mem_singleton.1 hq]; exact List.mem_cons_self))

/-- Moves and immediates that give a store are plain ops. -/
theorem lopS_plain : ∀ (K : List Pole) (m m' : Regs), lopS K m = some m' → PlainOps K
  | [], _, _, _ => PlainOps.nil
  | p :: K, m, m', h => by
    cases p with
    | imm n d => exact PlainOps.cons rfl (lopS_plain K _ _ h)
    | mov s d =>
      simp only [lopS, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      exact PlainOps.cons rfl (lopS_plain K _ _ h)
    | _ => simp [lopS] at h

/-- The ops of a look into a `%lax` part that is whole are a move and immediates. -/
theorem laxWholeOps_plain (src g r : Nat) (h t : Need) : PlainOps (laxWholeOps src g r h t) :=
  PlainOps.cons rfl (PlainOps.cons rfl (PlainOps.map _ _ (fun _ _ => rfl)))

/-- `+look-path` adds plain ops. -/
theorem lookPath_plain : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → PlainOps lop → PlainOps lop' := by
  apply lookPath_ind (P := fun _ _ lop _ _ lop' _ => PlainOps lop → PlainOps lop')
  · intro lop g h; exact h
  · intro n lop g _ h; exact h
  · intro axe g0 r h t lop g n' lop' g' _ ih hl
    exact ih ((laxWholeOps_plain _ _ _ _ _).append hl)
  · intro axe n lop g x lop' g' _ _ _ _ ih; exact ih
  · intro axe n lop g x lop' g' _ _ _ _ ih; exact ih

/-- The fold of `+sure-require-look` adds plain ops. -/
theorem lookFold_plain : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → PlainOps lop → PlainOps lop'
  | [], n, lop, g, g', n', lop', h, hl => by cases h; exact hl
  | a :: l, n, lop, g, g', n', lop', h, hl => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    refine lookFold_plain l n1 lop1 g1 g' n' lop' h ?_
    unfold lookStep at hs
    by_cases ha1 : a = 1
    · subst ha1
      simp only [ite_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      exact hl
    · by_cases ha0 : a = 0
      · simp [ha0] at hs
      · simp only [ha1, ha0, ite_false] at hs
        exact lookPath_plain a (by omega) n lop g g1 n1 lop1 hs hl

/-- **The ops of `+sure-require-look` are plain**: moves and immediates. -/
theorem sureRequireLook_plain (sur : Sure LS) (g g' : Gen TM) (ned' : Need) (lop : List Pole)
    (h : sureRequireLook sur g = some ((ned', lop), g')) : PlainOps lop := by
  rw [sureRequireLook_eq] at h
  exact lookFold_plain _ _ _ g g' ned' lop h PlainOps.nil

/-- Closes a side goal `rtlHead body = false` of the append law of `runOps`, for a body that is written out or whose
fact is at hand; it fails on every other goal. -/
macro "rtl_head" : tactic =>
  `(tactic| (show rtlHead _ = false
             first
               | rfl
               | assumption
               | exact PlainOps.head (by assumption)
               | (simp only [rtlHead, Pole.isRtl, List.cons_append, List.nil_append, List.append_assoc]; done)))

/-- **Two lists of ops for two lists of requests apart in their registers**: the ops put later run first. -/
theorem OpsSem.append {N : Nat} {P : Regs → Prop} {K1 K2 : List Pole} {L1 L2 : List Req} (h1 : OpsSem N P K1 L1)
    (h2 : OpsSem N P K2 L2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) :
    OpsSem N P (K2 ++ K1) (L1 ++ L2) := by
  refine ⟨endsPlain_app h1.1 h2.1, ?_⟩
  intro σ O scry st tr m m' hA hp
  rw [fills_swap L1 L2 m hap, fills_append, runOps_append_end O scry K2 h2.1]
  have a := h2.2 O scry st tr m m' hA hp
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
    exact h1.2 O scry st tr m2 m3' hA2 hp2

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
      have hk := h.2 O scry st tr x y hM (hPM y e2)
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
    {bl bl' : TM Blob} (K : Nat → List Pole) (hKp : ∀ o, C o → endsPlain (K o) = true) {rq rq' : List Req}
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
      (blockStep_pre hP O scry b (K j.there) (Or.inl (hKp _ hC.1)) hrb.par hrb.body hrb.fin _ _ st tr m m' j hC.2 hR.1 hR.2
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
    simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
    subst h
    refine ⟨fun x => ?_, by cases g; simp only at hd; subst hd; rfl, Nat.le_refl _⟩
    simp only [HoonMap.get_put]
    by_cases hx : x = o
    · subst hx; simp [hb]
    · simp only [hx, ite_false]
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

/-! ## 6. `StOK` of a state with ops in front of blocks -/

theorem aliasDst_mem {p : Pole} {d : Nat} (h : Opt.aliasDst p = some d) : d ∈ Opt.poleRegs p := by
  cases p <;> simp [Opt.aliasDst] at h <;> subst h <;> simp [Opt.poleRegs]

/-- (BLK-SHAPE) the step of `Prep`: ops in front of blocks change no parameter and no terminator.  (The field `cel`:)
it takes `BlkCel` of the new state: from a law of the walk by `BlkShape.wk` / `BlkShape.wkS`, from ops that define no
proxy by `BlkCel.prep` (`BlkShape.prep`). -/
theorem BlkShape.prepB {s s' : GenSf TM} (h : BlkShape s) {K : Nat → List Pole} {g' : Comp.Gen TM}
    (hp : Prep K s.g g') (e : s'.g.blocks = g'.blocks) (hC : BlkCel s')
    (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') (hO : RawOnceB s') : BlkShape s' :=
  h.keep (fun o => by
    rw [e, hp.blocks]
    cases HoonMap.get s.g.blocks o <;> rfl) hC hM hO

/-- (RAW-ONCE) of the step of `Prep`: at every block the destinations of the ops put in front are distinct and defined
by no block of the state, and no two blocks get one destination. -/
theorem RawOnceB.ofPrep {s s' : GenSf TM} (h : RawOnceB s) {K : Nat → List Pole} {g' : Comp.Gen TM}
    (hp : Prep K s.g g') (e : s'.g.blocks = g'.blocks)
    (hK : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → (opDsts (K o)).Nodup ∧ DefFresh s (opDsts (K o)))
    (hKK : ∀ o o' r, (HoonMap.get s.g.blocks o).isSome = true → (HoonMap.get s.g.blocks o').isSome = true →
      r ∈ opDsts (K o) → r ∈ opDsts (K o') → o = o') : RawOnceB s' :=
  h.prep (K := K) (fun o => by rw [e, hp.blocks]) hK hKK

/-- (RAW-ONCE) of a `Prep` that puts ops in front of ONE block. -/
theorem RawOnceB.ofPrep1 {s s' : GenSf TM} (h : RawOnceB s) {K : Nat → List Pole} {g' : Comp.Gen TM}
    (hp : Prep K s.g g') (e : s'.g.blocks = g'.blocks) (x : Nat) (hx : ∀ o, o ≠ x → K o = [])
    (hn : (opDsts (K x)).Nodup) (hf : DefFresh s (opDsts (K x))) : RawOnceB s' := by
  refine h.ofPrep hp e (fun o _ => ?_) (fun o o' r _ _ hr hr' => ?_)
  · by_cases c : o = x
    · rw [c]; exact ⟨hn, hf⟩
    · rw [hx o c]; exact ⟨List.nodup_nil, defFresh_nil s⟩
  · by_cases c : o = x
    · by_cases c' : o' = x
      · rw [c, c']
      · rw [hx o' c'] at hr'; cases hr'
    · rw [hx o c] at hr; cases hr

/-- **(RAW-ONCE) across a walk**: the ops put in front define new registers or registers of the requests `L` ((DEFS)
of the walk, `hdfs`), their destinations are distinct inside a block and across the blocks (the clause (ONCE) of the
walk, `hon`), and no block of the state defines a register of the requests (`hfr`: (ONCE) of the goal). -/
theorem RawOnceB.ofWalk {s s' : GenSf TM} (h : RawOnceB s) (hok : StOK s) {K : Nat → List Pole}
    {g' : Comp.Gen TM} {L : List Req} (hp : Prep K s.g g') (e : s'.g.blocks = g'.blocks)
    (hdfs : ∀ x, ∀ p ∈ K x, ∀ d, Opt.aliasDst p = some d → s.g.re ≤ d ∨ d ∈ regsOf L)
    (hon : (∀ x, (HoonMap.get s.g.blocks x).isSome = true → (opDsts (K x)).Nodup) ∧
      ∀ x y r, (HoonMap.get s.g.blocks x).isSome = true → (HoonMap.get s.g.blocks y).isSome = true →
        r ∈ opDsts (K x) → r ∈ opDsts (K y) → x = y)
    (hfr : DefFresh s (regsOf L)) : RawOnceB s' :=
  h.ofPrep hp e (fun o ho => ⟨hon.1 o ho, fun r hr o' b hb hm => by
    obtain ⟨p, hpK, hd⟩ := List.mem_filterMap.1 hr
    rcases hdfs o p hpK r hd with h1 | h1
    · have := hok.defs o' b hb r (List.mem_append_right _ hm); omega
    · exact hfr r h1 o' b hb hm⟩) hon.2

/-- (The field `cel`:) the ops put in front are guarded among themselves and define no proxy. -/
theorem BlkShape.prep {s : GenSf TM} (h : BlkShape s) {K : Nat → List Pole} {g' : Comp.Gen TM}
    (hp : Prep K s.g g')
    (hK : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → OpsCel (K o) ∧ NoPx s.g.cond (opDsts (K o)))
    (hKo : ∀ o, K o = [] ∨ CelLab s o)
    (hO : RawOnceB (⟨g', s.soft, s.sofp⟩ : GenSf TM)) :
    BlkShape (⟨g', s.soft, s.sofp⟩ : GenSf TM) :=
  h.prepB hp rfl (h.cel.prep (s' := ⟨g', s.soft, s.sofp⟩) (by show g'.cond = s.g.cond; rw [hp.rest])
    (fun o => by rw [hp.blocks]) hK)
    (fun hs => (h.monoC hs).prep (s' := ⟨g', s.soft, s.sofp⟩) (K := K)
      (fun _ _ _ _ _ hn => by
        have e : g'.cond = s.g.cond := by rw [hp.rest]
        show HoonMap.get g'.cond _ = none
        rw [e]; exact hn)
      (fun o => by rw [hp.blocks])
      (fun o b hb => (hKo o).imp id (fun hc => ⟨(hK o (by rw [hb]; rfl)).1, hc b hb⟩))) hO

/-- `StOK` of a state with ops in front of its blocks, when the ops name registers below the new `re-gen`. -/
theorem StOK_prep {s : GenSf TM} (h : StOK s) {K : Nat → List Pole} {g' : Gen TM} (hp : Prep K s.g g')
    (hK : ∀ o, ∀ p ∈ K o, ∀ x ∈ Opt.poleRegs p, x < g'.re) (hK0 : NoPl s K) : StOK ⟨g', s.soft, s.sofp⟩ := by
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
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  have htags : g'.tags = s.g.tags := by rw [hrest]
  refine ⟨by show g'.drop = false; rw [hdrop]; exact h.nodrop, ?_, ⟨rank, ?_, hrankS⟩, ?_, ?_, ?_, h.sofp,
    (fun o t ht => by
      have ht' : HoonMap.get s.g.tags o = some t := by rw [← htags]; exact ht
      show o < g'.bo
      rw [hbo]; exact h.tagl o t ht'),
    h.dom.blocks (Nat.le_of_eq hbo.symm) rfl rfl (fun x b' hb' => by
      obtain ⟨b, hb, rfl⟩ := hblk x b' hb'
      exact Or.inl ⟨b, hb, rfl, by rw [htags]; exact id⟩)
      (h.dom.shape.blocks rfl (fun x b hx => ⟨K x, by
          show HoonMap.get g'.blocks x = _
          rw [hp.blocks, hx]; rfl⟩)
        (fun x b _ hx => by show HoonMap.get g'.tags x = none; rw [htags]; exact hx) h.soft.regs
        (fun r _ hx => by show HoonMap.get g'.cond r = none; rw [hcond]; exact hx)
        (fun o c hc b hb => by
          show HoonMap.get g'.blocks c.plain = some b
          rw [hp.blocks, hb]
          show some (⟨b.par, K c.plain ++ b.body, b.fin⟩ : Blob) = some b
          rw [(hK0.1 o c hc).1]; rfl)
        (fun o c hc b' hb' p hp' => by
          obtain ⟨b, hb, rfl⟩ := hblk o b' hb'
          rcases List.mem_append.1 hp' with h1 | h1
          · exact Or.inl (hK0.2 o c hc p h1)
          · exact Or.inr ⟨b, hb, h1⟩)
        (fun o c hc b hb => by
          show HoonMap.get g'.blocks c.last = some b
          rw [hp.blocks, hb]
          show some (⟨b.par, K c.last ++ b.body, b.fin⟩ : Blob) = some b
          rw [(hK0.1 o c hc).2]; rfl)), ?_,
    zero_keep h.zero (Nat.le_of_eq hbo.symm) (fun o b' hb' => by
      obtain ⟨b, hb, _⟩ := hblk o b' hb'
      exact Or.inl (by rw [hb]; rfl))⟩
  rotate_right
  · refine h.soft.mono rfl rfl (Nat.le_of_eq hbo.symm) hp.re_le (fun o ho => ?_) (fun l _ hn => ?_)
    · show (HoonMap.get g'.blocks o).isSome = true
      rw [hp.blocks]
      cases hb : HoonMap.get s.g.blocks o with
      | none => rw [hb] at ho; cases ho
      | some b => rfl
    · show HoonMap.get g'.blocks l = none
      rw [hp.blocks, hn]; rfl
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

/-! ## 7. `runSoft` on a code with ops in front of its blocks

The principles of sections 3 and 5 for `runSoft`, with a hook on each side.  At a block the two hooks do nothing
(then the block is as in `blockStep_pre`), or no op is put in front of the block and the two hooks respect stores
that agree below `N` (`Hook.Resp`). -/

/-- A block of `runSoft` after its parameters: the requests, then the hook, the body, and the hook or the
terminator. -/
def blockRestX (O : Oracle σ) (scry : Noun) (X : Hook σ) (o : Nat) (b : Blob) (rqs : List Req) (st : σ)
    (tr : Trace) (a : Regs) : Option (BOut σ) :=
  match rqs.foldlM fillReq a with
  | Option.none => some (.inl (Tone.two tr, st))
  | some regs2 => restX O scry X o b st regs2 tr

theorem stepX_rest (O : Oracle σ) (scry : Noun) (X : Hook σ) (b : Blob) (rqs : List Req) (st : σ) (m : Regs)
    (tr : Trace) (j : Jmp) :
    stepX O scry X b rqs st m tr j = (evalPass j.args b.par m).bind (blockRestX O scry X j.there b rqs st tr) :=
  rfl

theorem blockRestX_inert {X : Hook σ} {o : Nat} (h : X.Inert o) (O : Oracle σ) (scry : Noun) (b : Blob)
    (rqs : List Req) (st : σ) (tr : Trace) (a : Regs) :
    blockRestX O scry X o b rqs st tr a = blockRest O scry b rqs st tr a := by
  unfold blockRestX blockRest restX
  cases List.foldlM fillReq a rqs with
  | none => rfl
  | some regs2 =>
    simp only [h.1, Option.bind_some]
    cases runOps O scry st regs2 tr b.body with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases x.1 with
      | zero p => simp only [h.2, Option.bind_some]
      | _ => rfl

/-- What the hooks of the two sides give on entry: both stuck, both a crash, or stores that agree below `N`, the
code side's meeting `P`. -/
def FillRel (N : Nat) (P : Regs → Prop) : Option (Option Regs) → Option (Option Regs) → Prop
  | none, none => True
  | some none, some none => True
  | some (some b), some (some b') => Agree N b b' ∧ P b'
  | _, _ => False

/-- What the hooks of the two sides give after the body. -/
def JumpRel (N : Nat) (P : Regs → Prop) (J : Jmp → Prop) :
    Option (Option (BOut σ)) → Option (Option (BOut σ)) → Prop
  | none, none => True
  | some none, some none => True
  | some (some x), some (some x') => BRel (fun b b' => Agree N b b' ∧ P b') J x x'
  | _, _ => False

/-- **The hooks of the two sides respect stores that agree below `N`** at the block `o`: on such stores, the
code side's meeting `P`, they give the same on entry and after the body, up to stores that agree below `N`. -/
structure Hook.Resp (N : Nat) (P : Regs → Prop) (J : Jmp → Prop) (X X' : Hook σ) (o : Nat) : Prop where
  fill : ∀ a a', Agree N a a' → P a' → FillRel N P (X.fill o a) (X'.fill o a')
  jump : ∀ (st : σ) (tr : Trace) a a', Agree N a a' → P a' → JumpRel N P J (X.jump o st a tr) (X'.jump o st a' tr)

/-- **A block with no op in front, with hooks that respect the stores.**  The block names registers below `N`
only. -/
theorem blockRestX_resp {N : Nat} {P : Regs → Prop} (hP : Stable N P) {J : Jmp → Prop} (O : Oracle σ)
    (scry : Noun) {X X' : Hook σ} {o : Nat} (hX : Hook.Resp N P J X X' o) (b : Blob)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (rqs rqs' : List Req) (st : σ) (tr : Trace) (a a' : Regs)
    (hE : EntryRel O scry N P [] st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin ∨ J j)
      (blockRestX O scry X o b rqs st tr a) (blockRestX O scry X' o b rqs' st tr a') := by
  unfold blockRestX
  unfold EntryRel at hE
  unfold fills at hE
  cases e : List.foldlM fillReq a rqs with
  | none =>
    rw [e] at hE
    rcases hE with h1 | ⟨m2', m3', h1, h2⟩
    · rw [h1]; exact rfl
    · simp [runOps] at h2
  | some m2 =>
    rw [e] at hE
    obtain ⟨m2', m3', h1, h2, hA, hPm⟩ := hE
    have e3 : m3' = m2' := by
      simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h2
      exact h2.2.1.symm
    subst e3
    rw [h1]
    simp only
    unfold restX
    have hf := hX.fill m2 m3' hA hPm
    cases f1 : X.fill o m2 with
    | none =>
      cases f2 : X'.fill o m3' with
      | none => trivial
      | some y => rw [f1, f2] at hf; exact hf.elim
    | some en =>
      cases f2 : X'.fill o m3' with
      | none => rw [f1, f2] at hf; cases en <;> exact hf.elim
      | some en' =>
        rw [f1, f2] at hf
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
            obtain ⟨hA3, hP3⟩ := hf
            simp only
            rcases (runOps_agree O scry b.body hbody st r3 r3' tr hA3).cases with
              ⟨g1, g2⟩ | ⟨t, c, c', tr1, st1, g1, g2, hC, hV, hV'⟩
            · rw [g1, g2]; trivial
            · rw [g1, g2]
              simp only [Option.bind_some]
              cases t with
              | zero v =>
                simp only
                have hPc : P c' := hP _ _ hP3 hV'
                have hj := hX.jump st1 tr1 c c' hC hPc
                cases j1 : X.jump o st1 c tr1 with
                | none =>
                  cases j2 : X'.jump o st1 c' tr1 with
                  | none => trivial
                  | some y => rw [j1, j2] at hj; exact hj.elim
                | some w =>
                  cases j2 : X'.jump o st1 c' tr1 with
                  | none => rw [j1, j2] at hj; cases w <;> exact hj.elim
                  | some w' =>
                    rw [j1, j2] at hj
                    simp only [Option.bind_some]
                    cases w with
                    | none =>
                      cases w' with
                      | none =>
                        exact ORel.mono (fun x x' hx => by rw [hx.1, hx.2]; exact ⟨hC, hPc⟩) (fun _ hj => Or.inl hj)
                          (finStep_agree hC O scry b.fin st1 tr1 hfin)
                      | some _ => exact hj.elim
                    | some y =>
                      cases w' with
                      | none => exact hj.elim
                      | some y' =>
                        exact ORel.mono (R := fun b b' => Agree N b b' ∧ P b') (J := J) (fun _ _ h => h)
                          (fun _ h => Or.inr h) (x := some y) (y := some y') hj
              | one v => exact rfl
              | two v => exact rfl

/-- At a block of the code: the two hooks do nothing, or no op is put in front and the two hooks respect the
stores, their jumps staying in `C` without arguments. -/
def HookOK (N : Nat) (P : Regs → Prop) (C : Nat → Prop) (K : Nat → List Pole) (X X' : Hook σ) (x : Nat) : Prop :=
  (X.Inert x ∧ X'.Inert x) ∨ (K x = [] ∧ Hook.Resp N P (fun j => C j.there ∧ j.args = []) X X' x)

/-- One block of the two codes after its parameters, from `EntryRel` and `HookOK`. -/
theorem blockRestX_pre {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) (O : Oracle σ) (scry : Noun)
    {X X' : Hook σ} (K : Nat → List Pole) (o : Nat) (hKp : endsPlain (K o) = true) (hX : HookOK N P C K X X' o) (b : Blob)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (rqs rqs' : List Req) (st : σ) (tr : Trace) (a a' : Regs)
    (hE : EntryRel O scry N P (K o) st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin ∨ (C j.there ∧ j.args = []))
      (blockRestX O scry X o b rqs st tr a) (blockRestX O scry X' o ⟨b.par, K o ++ b.body, b.fin⟩ rqs' st tr a') := by
  rcases hX with ⟨h1, h2⟩ | ⟨hK, hR⟩
  · rw [blockRestX_inert h1, blockRestX_inert h2]
    exact ORel.mono (fun _ _ h => h) (fun _ h => Or.inl h)
      (blockRest_pre hP O scry b (K o) (Or.inl hKp) hbody hfin rqs rqs' st tr a a' hE)
  · rw [hK] at hE ⊢
    exact blockRestX_resp hP O scry hR b hbody hfin rqs rqs' st tr a a' hE

/-- **`runFrom_prep` for `runSoft`.** -/
theorem runSoft_prep {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} {X X' : Hook σ} (K : Nat → List Pole) (hKp : ∀ o, C o → endsPlain (K o) = true)
    {rq rq' : List Req}
    (hbl : ∀ o, C o → HoonMap.get bl' o = (HoonMap.get bl o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hreg : ∀ o b, C o → HoonMap.get bl o = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ o, C o → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P (K o) st tr (fills a (rq.filter (·.o == o))) a' (rq'.filter (·.o == o)))
    (hXC : ∀ o, C o → HookOK N P C K X X' o)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hj : C j.there) (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (hA : Agree N m m') (hPm : P m') :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j := by
  refine runSoft_sim (fun j => C j.there ∧ ∀ r ∈ j.args.filterMap id, r < N) (fun a a' => Agree N a a' ∧ P a')
    ?_ st m m' tr j ⟨hj, hja⟩ ⟨hA, hPm⟩
  intro j hC st m m' tr hR
  rw [hbl _ hC.1]
  cases hb : HoonMap.get bl j.there with
  | none => trivial
  | some b =>
    obtain ⟨hrb, hcl⟩ := hreg _ b hC.1 hb
    simp only [Option.map_some, Option.bind_some]
    rw [stepX_rest, stepX_rest]
    rcases (evalPass_agree j.args b.par m m' hR.1 hC.2 hrb.par).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA', hV, hV'⟩
    · rw [e1, e2]; trivial
    · rw [e1, e2]
      refine ORel.mono (fun _ _ h => h) (fun j' hj' => ?_)
        (blockRestX_pre hP C O scry K j.there (hKp _ hC.1) (hXC _ hC.1) b hrb.body hrb.fin _ _ st tr a a'
          (hE _ hC.1 st tr a a' hA' (hP _ _ hR.2 hV')))
      rcases hj' with hj' | ⟨hj', ha⟩
      · exact ⟨hcl j' hj', fun r hr => hrb.fin r (jmpRegs_finRegs hj' r hr)⟩
      · exact ⟨hj', fun r hr => by rw [ha] at hr; cases hr⟩

/-- **The run of a prepared state from a target, for `runSoft`**: the hooks do nothing at the first block `t`. -/
theorem runSoft_tail_prep {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    (K : Nat → List Pole) {rq rq' : List Req} (t : Nat) (hKp : ∀ x, C x ∨ x = t → endsPlain (K x) = true) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (hXC : ∀ x, C x → HookOK N P C K X X' x)
    (st : σ) (m a1' : Regs) (tr : Trace)
    (hE2 : EntryRel O scry N P (K t) st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
    runSoft O bl X rq scry st m tr ⟨[], t⟩ = runSoft O bl' X' rq' scry st a1' tr ⟨[], t⟩ := by
  refine runSoft_step_rel (R := fun a a' => Agree N a a' ∧ P a') (J := fun j => j ∈ Opt.getJmps bt.fin)
    (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_
  · rw [stepX_inert (j := ⟨[], t⟩) hXt.1, stepX_inert (j := ⟨[], t⟩) hXt.2, blockStep_nopar O scry _ hpar,
      blockStep_nopar O scry ⟨bt.par, K t ++ bt.body, bt.fin⟩ hpar]
    exact blockRest_pre hP O scry bt (K t) (Or.inl (hKp t (Or.inr rfl))) hrt.body hrt.fin _ _ st tr m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runSoft_prep hP C K (fun x hx => hKp x (Or.inl hx)) hbl hreg hE hXC st1 a a' tr1 j1 (hsucc j1 hJ)
      (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 hR.2

/-- **The run of a prepared state from a new block that hops to `t`, for `runSoft`**: the hooks do nothing at the new block `o` and at `t`. -/
theorem runSoft_hop_prep {N : Nat} (C : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {X X' : Hook σ}
    (K : Nat → List Pole) {rq rq' : List Req} (o t : Nat) (hKp : ∀ x, C x ∨ x = t → endsPlain (K x) = true)
    (Ko : List Pole) (bt : Blob)
    (ho : HoonMap.get bl' o = some ⟨[], Ko, Termin.hop ⟨[], t⟩⟩) (hXo : X'.Inert o)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' →
      EntryRel O scry N (fun _ => True) (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (hXC : ∀ x, C x → HookOK N (fun _ => True) C K X X' x)
    (st : σ) (m : Regs) (tr : Trace) (Y : Option Regs)
    (hT1 : EntryRel O scry N (fun _ => True) Ko st tr Y m (rq'.filter (·.o == o)))
    (hT2 : match Y with
      | none => fills m (rq.filter (·.o == t)) = none
      | some a1 => ∀ a1', Agree N a1 a1' →
          EntryRel O scry N (fun _ => True) (K t) st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m tr ⟨[], o⟩ = runSoft O bl X rq scry st m tr ⟨[], t⟩ := by
  have hL : runSoft O bl' X' rq' scry st m tr ⟨[], o⟩ =
      match fills m (rq'.filter (·.o == o)) with
      | none => some (Tone.two tr, st)
      | some m0 => (runOps O scry st m0 tr Ko).bind fun x =>
          match x.1 with
          | Tone.zero _ => runSoft O bl' X' rq' scry x.2.2.2 x.2.1 x.2.2.1 ⟨[], t⟩
          | _ => some (x.1, x.2.2.2) := by
    rw [runSoft_eq]
    show (HoonMap.get bl' o).bind _ = _
    rw [ho]
    simp only [Option.bind_some]
    rw [stepX_inert (j := ⟨[], o⟩) hXo, blockStep_nopar O scry _ rfl]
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
  have hRcrash : fills m (rq.filter (·.o == t)) = none → runSoft O bl X rq scry st m tr ⟨[], t⟩ = some (Tone.two tr, st) := by
    intro hf
    rw [runSoft_eq]
    show (HoonMap.get bl t).bind _ = _
    rw [hbt]
    simp only [Option.bind_some]
    rw [stepX_inert (j := ⟨[], t⟩) hXt.1, blockStep_nopar O scry _ hpar]
    unfold blockRest
    unfold fills at hf
    rw [hf]; rfl
  rw [hL]
  unfold EntryRel at hT1
  revert hT1 hT2
  cases Y with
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
    exact (runSoft_tail_prep (Stable.true N) C K t hKp bt hbt hpar hbt' hrt hXt hsucc hbl hreg
      (fun x hx st tr a a' hA' _ => hE x hx st tr a a' hA') hXC st m m1 tr (hT2 m1 hA)).symm

/-! ## 8. The hooks of a state on two stores -/

/-- The parts of a product stored in registers below `N`, on two stores that agree below `N`. -/
theorem storeParts_agree {N : Nat} : ∀ (pros : List Nat) (vs : List Noun) (m m' : Regs), Agree N m m' →
    (∀ r ∈ pros, r < N) →
    Agree N (storeParts pros vs m) (storeParts pros vs m') ∧ Above N m (storeParts pros vs m) ∧
      Above N m' (storeParts pros vs m')
  | [], _, m, m', h, _ => ⟨h, Above.refl _ _, Above.refl _ _⟩
  | _ :: _, [], m, m', h, _ => ⟨h, Above.refl _ _, Above.refl _ _⟩
  | p :: ps, v :: vs, m, m', h, hp => by
    have ih := storeParts_agree ps vs (store p v m) (store p v m') (h.put p (some v))
      (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    have hp0 : p < N := hp p List.mem_cons_self
    exact ⟨ih.1, (Above.put N m p (some v) hp0).trans ih.2.1, (Above.put N m' p (some v) hp0).trans ih.2.2⟩

/-- `afterParts` on two stores that agree below `N`, the registers of the product below `N`. -/
theorem afterParts_agree {N : Nat} {m m' : Regs} (h : Agree N m m') (st : σ) (tr : Trace) {pros : List Nat}
    (ret : Rets) (hd : ∀ r ∈ pros, r < N) (ton : Tone) :
    PRel N m m' (afterParts st m tr pros ret ton) (afterParts st m' tr pros ret ton) := by
  cases ton with
  | zero p =>
    simp only [afterParts]
    cases ret.parts p with
    | none => exact PRel.same h _ _ _
    | some vs =>
      obtain ⟨a, b, c⟩ := storeParts_agree pros vs m m' h hd
      exact ⟨rfl, rfl, rfl, a, b, c⟩
  | one b => exact PRel.same h _ _ _
  | two t => exact PRel.same h _ _ _

/-- The registers that the cut of a noun names are registers of its need. -/
theorem softCut_regs (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c →
      (∀ x ∈ c.own, x.1 ∈ flattenNeed ned) ∧ ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, r ∈ flattenNeed ned
  | Need.none, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨fun _ hx => (by cases hx), fun _ ht => (by cases ht)⟩
  | Need.lax _ _ _ _, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨fun _ hx => (by cases hx), fun _ ht => (by cases ht)⟩
  | Need.this r, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨fun x hx => (by rw [List.mem_singleton.1 hx]; simp [flattenNeed]), fun _ ht => (by cases ht)⟩
  | Need.pair hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨fun _ hx => (by cases hx), fun t ht r hr => (by rw [List.mem_singleton.1 ht] at hr; exact hr)⟩
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have ih1 := softCut_regs sur k hh a _ _ x hx
        have ih2 := softCut_regs sur k tt b _ _ y hy
        constructor
        · intro z hz
          simp only [flattenNeed, List.mem_append] at hz ⊢
          rcases hz with hz | hz
          · exact Or.inl (ih1.1 z hz)
          · exact Or.inr (ih2.1 z hz)
        · intro t ht r hr
          simp only [flattenNeed, List.mem_append] at ht ⊢
          rcases ht with ht | ht
          · exact Or.inl (ih1.2 t ht r hr)
          · exact Or.inr (ih2.2 t ht r hr)
  | Need.both rr hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨fun x hx => (by rw [List.mem_singleton.1 hx]; simp [flattenNeed]), fun t ht r hr => ?_⟩
      rw [List.mem_singleton.1 ht] at hr
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hr ⊢
      exact Or.inr hr
    · cases h
  | Need.both rr hh tt, Noun.cell a b, node, pre, c, h => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have ih1 := softCut_regs sur k hh a _ _ x hx
        have ih2 := softCut_regs sur k tt b _ _ y hy
        constructor
        · intro z hz
          simp only [flattenNeed, List.mem_cons, List.mem_append] at hz ⊢
          rcases hz with hz | hz | hz
          · exact Or.inl (by rw [hz])
          · exact Or.inr (Or.inl (ih1.1 z hz))
          · exact Or.inr (Or.inr (ih2.1 z hz))
        · intro t ht r hr
          simp only [flattenNeed, List.mem_cons, List.mem_append] at ht ⊢
          rcases ht with ht | ht
          · exact Or.inr (Or.inl (ih1.2 t ht r hr))
          · exact Or.inr (Or.inr (ih2.2 t ht r hr))

/-- The registers that the cut of a list of nouns names are registers of their needs. -/
theorem cutAll_regs {sur : NeedOrd} {k : Sock} {ts : List Taken} {c : Cut} (h : cutAll sur k ts = some c) :
    ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, ∃ tk ∈ ts, r ∈ flattenNeed tk.ned := by
  unfold cutAll at h
  cases hm : ts.mapM (cutOne sur k) with
  | none => rw [hm] at h; cases h
  | some cs =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro t ht r hr
    simp only [List.mem_flatMap] at ht
    obtain ⟨c0, hc0, ht⟩ := ht
    obtain ⟨tk, htk, hcut⟩ := mapM_mem hm c0 hc0
    unfold cutOne at hcut
    split at hcut
    · exact ⟨tk, htk, (softCut_regs sur k _ _ _ _ c0 hcut).2 t ht r hr⟩
    · cases hcut

theorem cutAll_own_regs {sur : NeedOrd} {k : Sock} {ts : List Taken} {c : Cut} (h : cutAll sur k ts = some c) :
    ∀ x ∈ c.own, ∃ tk ∈ ts, x.1 ∈ flattenNeed tk.ned := by
  unfold cutAll at h
  cases hm : ts.mapM (cutOne sur k) with
  | none => rw [hm] at h; cases h
  | some cs =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro x hx
    simp only [List.mem_flatMap] at hx
    obtain ⟨c0, hc0, hx⟩ := hx
    obtain ⟨tk, htk, hcut⟩ := mapM_mem hm c0 hc0
    unfold cutOne at hcut
    split at hcut
    · exact ⟨tk, htk, (softCut_regs sur k _ _ _ _ c0 hcut).1 x hx⟩
    · cases hcut

theorem fillOwn_agree {N : Nat} : ∀ (own : List (Nat × Noun)) (m m' : Regs), Agree N m m' →
    Agree N (fillOwn own m) (fillOwn own m')
  | [], _, _, h => h
  | x :: own, m, m', h => by
    unfold fillOwn
    simp only [List.foldl_cons]
    exact fillOwn_agree own _ _ (h.put _ _)

/-- `fillOwn` (every register of the cut receives its noun) writes below `N` when every register of the cut is below
`N`. -/
theorem fillOwn_above {N : Nat} : ∀ (own : List (Nat × Noun)) (m : Regs), (∀ x ∈ own, x.1 < N) →
    Above N m (fillOwn own m)
  | [], m, _ => Above.refl N m
  | x :: own, m, hc => by
    unfold fillOwn
    simp only [List.foldl_cons]
    exact (Above.put N m x.1 _ (hc x (List.mem_cons_self ..))).trans
      (fillOwn_above own _ (fun y hy => hc y (List.mem_cons_of_mem _ hy)))

/-! ### `fillOwnC`: the cut below a bound, a device of the proofs

`fillOwn` took a list `cal` (the registers of the callee's need) and gave a noun to the registers of the cut that are
in it.  Every register of the cut receives its noun.  The lemmas about the cut that are generic in `cal` are kept,
about `fillOwnC`, and are now read with `cal` the registers below `N` (`List.range N`): below `N` the two are the same
store (`fillOwn_C`), and they are the same store outright when every register of the cut is in `cal` (`fillOwnC_all`). -/

/-- The registers of `own` that are in `cal` receive their nouns. -/
def fillOwnC (cal : List Nat) (own : List (Nat × Noun)) (m : Regs) : Regs :=
  own.foldl (fun m x => if cal.contains x.1 then HoonMap.put m x.1 (some x.2) else m) m

theorem fillOwnC_agree {N : Nat} (cal : List Nat) : ∀ (own : List (Nat × Noun)) (m m' : Regs), Agree N m m' →
    Agree N (fillOwnC cal own m) (fillOwnC cal own m')
  | [], _, _, h => h
  | x :: own, m, m', h => by
    unfold fillOwnC
    simp only [List.foldl_cons]
    split
    · exact fillOwnC_agree cal own _ _ (h.put _ _)
    · exact fillOwnC_agree cal own _ _ h

/-- When every register of the cut is in `cal`, `fillOwnC cal` is `fillOwn`. -/
theorem fillOwnC_all (cal : List Nat) : ∀ (own : List (Nat × Noun)) (m : Regs), (∀ x ∈ own, x.1 ∈ cal) →
    fillOwnC cal own m = fillOwn own m
  | [], _, _ => rfl
  | x :: own, m, h => by
    show fillOwnC cal own (if cal.contains x.1 then HoonMap.put m x.1 (some x.2) else m) =
      fillOwn own (HoonMap.put m x.1 (some x.2))
    rw [ite_eq_left (List.contains_iff_mem.2 (h x (List.mem_cons_self ..)))]
    exact fillOwnC_all cal own _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Below `N`, `fillOwn` is `fillOwnC` of the registers below `N`.** -/
theorem fillOwn_C {N : Nat} : ∀ (own : List (Nat × Noun)) (m : Regs),
    Agree N (fillOwn own m) (fillOwnC (List.range N) own m)
  | [], m => Agree.refl N m
  | x :: own, m => by
    show Agree N (fillOwn own (HoonMap.put m x.1 (some x.2)))
      (fillOwnC (List.range N) own (if (List.range N).contains x.1 then HoonMap.put m x.1 (some x.2) else m))
    by_cases hc : (List.range N).contains x.1 = true
    · rw [ite_eq_left hc]; exact fillOwn_C own _
    · rw [ite_eq_right hc]
      have hx : N ≤ x.1 := by
        apply Nat.le_of_not_lt
        intro h
        exact hc (List.contains_iff_mem.2 (List.mem_range.2 h))
      exact (fillOwn_C own _).trans
        (fillOwnC_agree _ own _ _ (Agree.put_right (Agree.refl N m) x.1 (some x.2) hx).symm)

theorem rests_above {N : Nat} (d : Nat → Noun) : ∀ (rs : List Nat) (m : Regs), (∀ r ∈ rs, r < N) →
    Above N m (rests d rs m) := by
  intro rs m h x hx
  exact rests_get d rs m x (fun hm => absurd (h x hm) (by omega))

theorem fillTries_agree {N : Nat} : ∀ (tries : List (Nat × Noun × Need)) (m m' : Regs), Agree N m m' →
    Agree N (fillTries tries m) (fillTries tries m')
  | [], _, _, h => h
  | t :: tries, m, m', h => by
    unfold fillTries
    simp only [List.foldl_cons]
    have := fillNeed_agree whole t.2.2 t.2.1 m m' h
    cases e1 : fillNeed whole t.2.2 t.2.1 m with
    | none =>
      cases e2 : fillNeed whole t.2.2 t.2.1 m' with
      | none => exact fillTries_agree tries _ _ (rests_agree _ _ _ _ h)
      | some b => rw [e1, e2] at this; exact this.elim
    | some a =>
      cases e2 : fillNeed whole t.2.2 t.2.1 m' with
      | none => rw [e1, e2] at this; exact this.elim
      | some b =>
        rw [e1, e2] at this
        exact fillTries_agree tries _ _ this

theorem fillTries_above {N : Nat} : ∀ (tries : List (Nat × Noun × Need)) (m : Regs),
    (∀ t ∈ tries, ∀ r ∈ flattenNeed t.2.2, r < N) → Above N m (fillTries tries m)
  | [], m, _ => Above.refl N m
  | t :: tries, m, h => by
    unfold fillTries
    simp only [List.foldl_cons]
    have ht := h t (List.mem_cons_self ..)
    have ih := fun m1 => fillTries_above tries m1 (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    cases e1 : fillNeed whole t.2.2 t.2.1 m with
    | none => exact (rests_above _ _ m ht).trans (ih _)
    | some a =>
      refine Above.trans (fun x hx => ?_) (ih _)
      exact fillNeed_get whole t.2.2 t.2.1 m a e1 x (fun hm => absurd (ht x hm) (by omega))

theorem subjectOf_agree {N : Nat} {m m' : Regs} (h : Agree N m m') (tom : List (Nat × Noun)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), (∀ r ∈ flattenNeed ned, r < N) →
      subjectOf tom m' ned axe k = subjectOf tom m ned axe k
  | Need.none, axe, k, _ => by unfold subjectOf; rfl
  | Need.lax _ _ _ _, axe, k, _ => by unfold subjectOf; rfl
  | Need.this r, axe, k, hr => by
    unfold subjectOf
    dsimp only
    rw [read_agree h (hr r (by simp [flattenNeed]))]
  | Need.both r _ _, axe, k, hr => by
    unfold subjectOf
    dsimp only
    rw [read_agree h (hr r (by simp [flattenNeed]))]
  | Need.pair hh tt, axe, k, hr => by
    unfold subjectOf
    dsimp only
    rw [subjectOf_agree h tom hh _ _ (fun r hx => hr r (by simp [flattenNeed, hx])),
      subjectOf_agree h tom tt _ _ (fun r hx => hr r (by simp [flattenNeed, hx]))]

/-- The nouns taken apart at the block of a bond are the same on two stores that agree below `N`, in two states
whose hooks do the same there. -/
theorem takenAt_agree {N : Nat} {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall}
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1) (hp : pend s' rq' o = pend s rq o)
    (hsrc : ∀ x ∈ e.req, unproxy s.g.cond x.1 < N) {a a' : Regs} (hA : Agree N a a') :
    takenAt s' rq' o e a' = takenAt s rq o e a := by
  rw [takenAt_eq, takenAt_eq, hp]
  congr 1
  refine mapM_congr_mem (fun x hx => ?_)
  unfold takeRec
  rw [hu x (List.mem_reverse.1 hx), read_agree hA (hsrc x (List.mem_reverse.1 hx))]

/-- The needs of the nouns taken apart are the needs of the recorded requests and of the requests at the
labels. -/
theorem takenAt_regs {N : Nat} {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall} {a : Regs}
    (hreq : ∀ x ∈ e.req, ∀ r ∈ flattenNeed x.2.1, r < N)
    (hpend : ∀ ts, pend s rq o = some ts → ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N)
    {ts : List Taken} (h : takenAt s rq o e a = some ts) : ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N := by
  rw [takenAt_eq] at h
  cases h1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
  | none => rw [h1] at h; cases h
  | some A =>
    cases h2 : pend s rq o with
    | none => rw [h1, h2] at h; cases h
    | some B =>
      rw [h1, h2] at h
      simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h
      intro t ht r hr
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨x, hx, hf⟩ := mapM_mem h1 t ht
        unfold takeRec at hf
        split at hf
        · cases hv : read (unproxy s.g.cond x.1) a with
          | none => rw [hv] at hf; cases hf
          | some v =>
            rw [hv] at hf
            simp only [Option.map_some, Option.some.injEq] at hf
            subst hf
            exact hreq x (List.mem_reverse.1 hx) r hr
        · cases hf
      · exact hpend B h2 t ht r hr

/-- **The hooks of two states respect stores that agree below `N`** at the block of the bond of a soft call that
both have, when the hooks read the same (the registers behind the recorded sources, the requests at the labels)
and every register that they read or write is below `N`. -/
theorem softX_resp {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e)
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1) (hp : pend s' rq' o = pend s rq o)
    (hsrc : ∀ x ∈ e.req, unproxy s.g.cond x.1 < N)
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → ∀ r ∈ e.pros, r < N)
    (hreq : ∀ x ∈ e.req, ∀ r ∈ flattenNeed x.2.1, r < N)
    (hpend : ∀ ts, pend s rq o = some ts → ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.Resp N P J (softX O scry s rq) (softX O scry s' rq') o := by
  constructor
  · intro a a' hA hPa
    simp only [softX, he, he', softFill]
    rw [takenAt_agree hu hp hsrc hA]
    cases ht : takenAt s rq o e a with
    | none => trivial
    | some ts =>
      simp only [Option.map_some]
      cases hc : cutAll e.sur e.b.less ts with
      | none => trivial
      | some c =>
        simp only [Option.map_some]
        refine ⟨fillTries_agree _ _ _ (fillOwn_agree _ _ _ hA), hP _ _ hPa ?_⟩
        refine (fillOwn_above _ a' (fun y hy => ?_)).trans (fillTries_above _ _ (fun t htt r hr => ?_))
        · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hc y hy
          exact takenAt_regs hreq hpend ht tk htk _ hr'
        · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hc t htt r hr
          exact takenAt_regs hreq hpend ht tk htk r hr'
  · intro st tr a a' hA hPa
    simp only [softX, he, he', softJump]
    rw [takenAt_agree hu hp hsrc hA]
    cases ht : takenAt s rq o e a with
    | none => trivial
    | some ts =>
      simp only [Option.bind_some]
      cases hc : cutAll e.sur e.b.less ts with
      | none => trivial
      | some c =>
        simp only [Option.bind_some]
        split
        · trivial
        · rw [subjectOf_agree hA _ e.ned 1 (softKno e) hned]
          cases hS : subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) a e.ned 1 (softKno e) with
          | none => trivial
          | some S =>
            simp only [Option.bind_some]
            by_cases hk1 : e.kin = 1
            · simp only [ite_eq_left hk1]
              cases O.call st e.b true [S] tr scry with
              | none => trivial
              | some r => exact rfl
            · simp only [ite_eq_right hk1]
              by_cases hk0 : e.kin = 0
              · simp only [ite_eq_left hk0]
                cases O.call st e.b true [S] tr scry with
                | none => trivial
                | some r =>
                  simp only [Option.bind_some]
                  rcases (afterParts_agree hA r.2 tr e.ret (hpro hk0) r.1).cases with
                    ⟨g1, g2⟩ | ⟨t, b, b', tr1, st1, g1, g2, hB, hV, hV'⟩
                  · rw [g1, g2]; trivial
                  · rw [g1, g2]
                    simp only [Option.map_some]
                    cases t with
                    | zero v => exact ⟨rfl, rfl, rfl, ⟨hB, hP _ _ hPa hV'⟩, hJ hk1⟩
                    | one v => exact rfl
                    | two v => exact rfl
              · simp only [ite_eq_right hk0]
                by_cases hk2 : e.kin = 2
                · simp only [ite_eq_left hk2]
                  exact ⟨rfl, rfl, rfl, ⟨hA, hPa⟩, hJ hk1⟩
                · simp only [ite_eq_right hk2]; trivial

/-- **The hooks of a state and of a later state that has ops in front of blocks**, on a set `C` of blocks of the
first state: `HookOK`, when the soft calls with a bond in `C` and the old proxies are the same, no op is in front
of the block of a bond, the requests at the labels of each call are the same, and the registers of the requests
at soft labels are below `N`. -/
theorem hookOK_of {s s' : GenSf TM} (hok : StOK s) {N : Nat} (hN : s.g.re ≤ N) {P : Regs → Prop} (hP : Stable N P)
    (C : Nat → Prop) (K : Nat → List Pole) (O : Oracle σ) (scry : Noun) {rq rq' : List Req}
    (hsoft : ∀ x, C x → HoonMap.get s'.soft x = HoonMap.get s.soft x)
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hK : ∀ x e, C x → HoonMap.get s.soft x = some e → K x = [])
    (hp : ∀ x e, C x → HoonMap.get s.soft x = some e → pend s' rq' x = pend s rq x)
    (hreg : ∀ q ∈ labs s rq, ∀ r ∈ flattenNeed q.sur.ned, r < N)
    (hC : ∀ x e, C x → HoonMap.get s.soft x = some e → e.kin ≠ 1 → C e.out)
    (x : Nat) (hx : C x) : HookOK N P C K (softX O scry s rq) (softX O scry s' rq') x := by
  cases he : HoonMap.get s.soft x with
  | none => exact Or.inl ⟨softX_inert he, softX_inert (by rw [hsoft x hx]; exact he)⟩
  | some e =>
    refine Or.inr ⟨hK x e hx he, softX_resp hP O scry he (by rw [hsoft x hx]; exact he) (fun y hy => ?_)
      (hp x e hx he) (fun y hy => ?_) (fun r hr => ?_) (fun hk => ?_) (fun y hy r hr => ?_) (fun ts hts t ht r hr => ?_)
      _ (fun hk => ⟨hC x e hx he hk, rfl⟩)⟩
    · exact unproxy_congr (hcond _ (hok.soft.req x e he y hy).1)
    · exact Nat.lt_of_lt_of_le (unproxy_lt hok (hok.soft.req x e he y hy).1) hN
    · exact Nat.lt_of_lt_of_le ((hok.soft.regs x e he).1 r hr) hN
    · exact fun r hr => Nat.lt_of_lt_of_le ((hok.soft.pros x e he hk).1 r hr) hN
    · exact Nat.lt_of_lt_of_le ((hok.soft.req x e he y hy).2 r hr) hN
    · obtain ⟨q, hq, hn⟩ := pend_regs hts t ht
      rw [hn] at hr
      exact hreg q hq r hr

end Formalization.SkaModel.RunSpec
