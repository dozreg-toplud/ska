import proofs.Sound.Run.RunSoftEmitStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a tail call on the flag path

Small facts for a tail call (kind 1) that `+soft-emit` closes with tries on the flag path (`flag`).

1. `flow_hop`, `hardCuts_tops_nolax`, `softFlagLoop_flag`: the hop into a block, the cuts of the tops, the loop of the tries.
2. `SubjOK`: (SUBJ), the one hypothesis about the path where a part handed on does not fit. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Small facts -/

/-- The open code flows through a block `[~ ~ %hop t]` with no hook and no request. -/
theorem flow_hop {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat} {t : Jmp}
    (hb : HoonMap.get bl x = some ⟨[], [], Termin.hop t⟩) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    (st : σ) (m : Regs) (tr : Trace) :
    Flow O scry bl X rq (.inr (st, m, tr, ⟨[], x⟩)) (.inr (st, m, tr, t)) := by
  refine Flow.step hb ?_ (Flow.done _)
  have e : stepX O scry X ⟨[], [], Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨[], x⟩ =
      blockRest O scry ⟨[], [], Termin.hop t⟩ [] st tr m := by
    rw [stepX_inert hX]
    exact (congrArg (fun l => blockStep O scry ⟨[], [], Termin.hop t⟩ l st m tr ⟨[], x⟩) hrq).trans
      (blockStep_nopar O scry _ rfl [] st m tr x)
  rw [e]
  simp [blockRest, runOps, finStep]

/-- A part that a cut hands on has no `%lax` where the need has none. -/
theorem hardCut_tops_nolax (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (H : HCut),
    hardCut sur k ned v node pre = some H → noLax ned = true → ∀ t ∈ H.tops, noLax t.2.2 = true
  | Need.none, v, node, pre, H, h, _, t, ht => by
    simp only [hardCut, Option.some.injEq] at h; subst h; cases ht
  | Need.lax _ _ _ _, v, node, pre, H, h, _, t, ht => by
    simp only [hardCut, Option.some.injEq] at h; subst h; cases ht
  | Need.this r, v, node, pre, H, h, _, t, ht => by
    simp only [hardCut] at h
    split at h
    · cases h
      simp only [List.mem_singleton] at ht
      subst ht; rfl
    · cases h; cases ht
  | Need.pair hh tt, v, node, pre, H, h, hl, t, ht => by
    have hl' : noLax hh = true ∧ noLax tt = true := by simpa [noLax] using hl
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        rcases List.mem_append.1 ht with h1 | h1
        · exact hardCut_tops_nolax sur k hh a _ _ X hX hl'.1 t h1
        · exact hardCut_tops_nolax sur k tt b _ _ Y hY hl'.2 t h1
  | Need.both d hh tt, v, node, pre, H, h, hl, t, ht => by
    have hl' : noLax hh = true ∧ noLax tt = true := by simpa [noLax] using hl
    cases v with
    | atom n =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · cases h
    | cell a b =>
      simp only [hardCut] at h
      split at h
      · cases h
        simp only [List.mem_singleton] at ht
        subst ht; exact hl
      · obtain ⟨X, hX, h⟩ := optB_some h
        obtain ⟨Y, hY, h⟩ := optM_some h
        subst h
        rcases List.mem_append.1 ht with h1 | h1
        · exact hardCut_tops_nolax sur k hh a _ _ X hX hl'.1 t h1
        · exact hardCut_tops_nolax sur k tt b _ _ Y hY hl'.2 t h1

/-- The parts handed on by the cuts of requests whose needs hold no `%lax` hold none. -/
theorem hardCuts_tops_nolax (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (H : HCut), hardCuts sur k og V reqs = some H →
      (∀ q ∈ reqs, noLax q.2.1 = true) → ∀ t ∈ H.tops, noLax t.2.2 = true
  | [], H, h, _, t, ht => by
    simp only [hardCuts, Option.some.injEq] at h; subst h; cases ht
  | q :: rest, H, h, hl, t, ht => by
    simp only [hardCuts] at h
    obtain ⟨X, hX, h⟩ := optB_some h
    obtain ⟨Y, hY, h⟩ := optM_some h
    subst h
    rcases List.mem_append.1 ht with h1 | h1
    · exact hardCut_tops_nolax sur k _ _ _ _ X hX (hl q (List.mem_cons_self ..)) t h1
    · exact hardCuts_tops_nolax sur k og V rest Y hY (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) t h1

/-- The flag that the loop of `flag` answers is the first flag or one of the flags. -/
theorem softFlagLoop_flag (f0 : Nat) : ∀ (L : List (Nat × Nat × Need)) (F : List Nat) (nxt : Nat) (g g' : Gen TM)
    (r : Nat × Nat), softFlagLoop f0 L F nxt g = some (r, g') → r.2 = f0 ∨ r.2 ∈ F
  | [], F, nxt, g, g', r, h => by
    have e : some ((nxt, f0), g) = some (r, g') := h
    cases e
    exact Or.inl rfl
  | _ :: _, [], nxt, g, g', r, h => by
    have e : (Option.none : Option ((Nat × Nat) × Gen TM)) = some (r, g') := h
    cases e
  | (q, rr, ned) :: tops, fl :: fla, nxt, g, g', r, h => by
    unfold softFlagLoop at h
    obtain ⟨n, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨fir', f'⟩, g2, h2, h⟩ := bindC_some h
    have e : some ((fir', fl), g2) = some (r, g') := h
    cases e
    exact Or.inr (List.mem_cons_self ..)

/-! ## 2. (SUBJ) -/

/-- **(SUBJ)**, the path of an open call `e` at the block `o` where a part handed on does not fit, as one hypothesis.
`a` is a store at the end of the body of the head, in which the sources of the recorded requests hold the nouns `V`;
the cuts of the ops give `H` and a part does not fit; `mo` is the store of the open code on entry to the block of the
bond (`softFill`: a try per cell); `mc` is a store of the closed code there: `closedFill` below `re-gen` (a part all
or nothing), every part handed on in its register.  Then the body `bodyO` of the block of the bond does not crash on
`mo`; where `softSubj` answers behind it, it answers a subject `S`; and the closed code runs the body on `mc` with the
same trace and state, and behind it the walks `wal` and the ops `kon` of `+soft-cons` leave in `rub` the noun `S`
itself (`KonOK`). -/
def SubjOK (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall)
    (topsC : List (Nat × Nat × Need)) (N : Nat) (wal : List SoftWalk) (bodyO kon : List Pole) (rub : Nat) :
    Prop :=
  ∀ (V : Nat → Noun) (H : HCut) (st : σ) (tr : Trace) (a mo mc : Regs),
    (∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
      read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1))) →
    hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some H →
    (H.tops.all fun c => fits c.2.2 c.2.1) = false →
    softFill s rq o e a = some (some mo) →
    (∀ y, y < s.g.re → HoonMap.get mc y = HoonMap.get (closedFill H.tops (fillOwn H.own a)) y) →
    All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mc = some c.2.1) topsC H.tops →
    ∀ (t : Tone) (mo3 : Regs) (tr2 : Trace) (st2 : σ),
      runOps O scry st mo tr bodyO = some (t, mo3, tr2, st2) →
      ∃ p, t = Tone.zero p ∧ ∀ w, softSubj s rq o e mo3 = some w → ∃ S, w = some S ∧
        ∃ p' mc3, runOps O scry st mc tr bodyO = some (Tone.zero p', mc3, tr2, st2) ∧
          KonOK O scry (unproxy s.g.cond) N wal kon rub st2 tr2 mc3 S

end Formalization.SkaModel.RunSpec
