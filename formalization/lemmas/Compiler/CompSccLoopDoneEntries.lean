import lemmas.Compiler.CompSccLoopSoftMemDone2

/-! # The entries of the members done so far (track I7, LEDGER 10 `scc`)

The loop's relation `LoopRS` says of `map-local` that every value is a straight's noun (`MlStr`)
with the model's need (`MlExact`).  The leaf `SccFinal` (`Glue/SccLeaf.lean`) needs the CONTENT of
the entries the final pass writes.  The final pass is a fold of `member b %done ..` over
`~(tap in scc)`, on the `map-local` of the sweeps (placeholders `[need 0 ~]`): each step puts the
real straight at its own bell, so the content is a statement about the members done SO FAR.

* `MlDone W done ML`: every bell of `done` has a value in `ML` that `W` relates to it;
  `mlDone_nil`, `mlDone_put` (a `+put:by` at `b` of a value `W` relates to `b` adds `b`), `mlDone_all`
  (when every key is done, every value is `W`'s: the content relation of the final `map-local`).
* `mlDone_step`: a step that puts `W`'s value at its member keeps the invariant; with
  `memDoneEnt_realS2` (`CompSccLoopSoftMemDone2.lean`: the `%done` gate on the soft model with the
  entry it writes, `W := FinEnt r snd order kids`) this is the gate of the final fold with the list
  of the members done so far.

* **`fin_scc_entries`** (track I10): the final pass on the soft model with its entries.
  `fin_fold` and `fin_scc_gate` (`CompSccLoopFin.lean`) take a list-indexed invariant `I` of
  `map-local` as a parameter (trivial by default); at `I := MlDone (FinEnt r snd order kids)` the
  step is `mlDone_step` at `memDoneEnt_realS2`, so after `final` every member has its `FinEnt`
  entry, and every value of `map-local` is one (`mlDone_all`) when the model's keys are members.

Track I14: the invariant also reads the model state.  `PassEnt W f s0 l k v`: `k` is in `l` and `W`
holds at the state the fold of `f` over the members before `k` reaches from `s0`; `PassDone`: the
state reached is the fold over the members done, each of which has its `PassEnt` value
(`passDone_nil`, `passDone_step`).  The parameter is threaded above `fin_scc_gate` since track I11
(`DoneInv`, `CompSccLoopFin.lean`; `doneInvS2`, `CompSccLoopSoft2Ent.lean`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

/-- **The members done so far have their entries**: at every bell of `done`, `map-local` holds a
value that `W` relates to the bell. -/
def MlDone (W : Noun → Noun → Prop) (done : List Noun) (ML : Noun) : Prop :=
  ∀ k ∈ done, ∃ v, Get ML k v ∧ W k v

theorem mlDone_nil (W : Noun → Noun → Prop) (ML : Noun) : MlDone W [] ML := fun k hk => by cases hk

/-- A `+put:by` at `b` of a value `W` relates to `b`: `b` is done, and the others keep their
values (also when `b` was done before: its value is the new one). -/
theorem mlDone_put {W : Noun → Noun → Prop} {done : List Noun} {ML ML' b v : Noun} (h : MlDone W done ML)
    (hm : IsMap mugF ML) (hp : putF mugF b v ML = some ML') (hv : W b v) : MlDone W (b :: done) ML' := by
  obtain ⟨out, hput, -, hget⟩ := putF_spec mugF ML b v hm
  rw [hp] at hput
  obtain rfl := Option.some.inj hput
  intro k hk
  by_cases e : k = b
  · subst e
    exact ⟨v, (hget _ _).2 (Or.inl ⟨rfl, rfl⟩), hv⟩
  · have hk' : k ∈ done := by
      rcases List.mem_cons.1 hk with h1 | h1
      · exact absurd h1 e
      · exact h1
    obtain ⟨w, hw, hW⟩ := h k hk'
    exact ⟨w, (hget _ _).2 (Or.inr ⟨e, hw⟩), hW⟩

/-- **A step that puts `W`'s value at its member keeps `MlDone`** (the conclusion of
`memDoneEnt_realS2` is this hypothesis at `W := FinEnt r snd order kids`). -/
theorem mlDone_step {W : Noun → Noun → Prop} {done : List Noun} {ML ML' b : Noun} (hJ : MlDone W done ML)
    (hm : IsMap mugF ML) (h : ∃ v, putF mugF b v ML = some ML' ∧ W b v) : MlDone W (b :: done) ML' := by
  obtain ⟨v, hp, hv⟩ := h
  exact mlDone_put hJ hm hp hv

/-- **When every key is done, every value is `W`'s**: the content relation of `map-local` at the
end of the final pass (its keys are the members, `MlExact`, and every member is done). -/
theorem mlDone_all {W : Noun → Noun → Prop} {done : List Noun} {ML : Noun} (hm : IsMap mugF ML)
    (h : MlDone W done ML) (hk : ∀ k v, Get ML k v → k ∈ done) : ∀ k v, Get ML k v → W k v := by
  intro k v hv
  obtain ⟨w, hw, hW⟩ := h k (hk k v hv)
  rw [Get.unique hm hv hw]
  exact hW

/-! ## The entries, each at its state of the pass (track I14) -/

/-- **The entry of `k` in a pass over `l` from the state `s0`**: `k` is in `l`, and `W` relates `k`
and `v` at the state the fold of `f` over the members BEFORE `k` reaches from `s0`. -/
def PassEnt {σ : Type} (W : σ → Noun → Noun → Prop) (f : σ → Noun → σ) (s0 : σ) (l : List Noun) (k v : Noun) :
    Prop :=
  ∃ pre post, l = pre ++ k :: post ∧ W (pre.foldl f s0) k v

/-- **The invariant of a pass with its states**: the state reached is the fold of `f` over the
members done so far (in the order of the pass) from `s0`, and each of them has in `map-local` its
`PassEnt` value. -/
def PassDone {σ : Type} (W : σ → Noun → Noun → Prop) (f : σ → Noun → σ) (s0 : σ) (done : List Noun) (st : σ)
    (ML : Noun) : Prop :=
  st = done.reverse.foldl f s0 ∧ MlDone (PassEnt W f s0 done.reverse) done ML

theorem passDone_nil {σ : Type} (W : σ → Noun → Noun → Prop) (f : σ → Noun → σ) (s0 : σ) (ML : Noun) :
    PassDone W f s0 [] s0 ML := ⟨rfl, mlDone_nil _ _⟩

/-- **A step that puts at its member the value `W` gives at the state before the step keeps
`PassDone`**, at the state after the step. -/
theorem passDone_step {σ : Type} {W : σ → Noun → Noun → Prop} {f : σ → Noun → σ} {s0 st : σ} {done : List Noun}
    {ML ML' b : Noun} (h : PassDone W f s0 done st ML) (hm : IsMap mugF ML)
    (hv : ∃ v, putF mugF b v ML = some ML' ∧ W st b v) : PassDone W f s0 (b :: done) (f st b) ML' := by
  obtain ⟨rfl, hd⟩ := h
  obtain ⟨v, hp, hw⟩ := hv
  refine ⟨by simp [List.foldl_append], ?_⟩
  refine mlDone_step (W := PassEnt W f s0 (b :: done).reverse) (fun k hk => ?_) hm
    ⟨v, hp, done.reverse, [], by simp, hw⟩
  obtain ⟨v', hg, pre, post, e, hw'⟩ := hd k hk
  exact ⟨v', hg, pre, post ++ [b], by simp [e], hw'⟩

/-- **The final pass on the soft model, with its entries** (track I10): `fin_scc_gate` at the
`%done` gate `memGate_done_realS2` with the list-indexed invariant `PassDone (FinEnt ..)` (the step
is `passDone_step` at `memDoneEnt_realS2`).  After `final`, every member has a value in `map-local`
that is the noun of `finishLFCS2` at the data of its `%done` compile (`FinEnt`) on the state the
pass had reached at that member (`PassEnt`, track I14), and every value of `map-local` is such a
noun when the model's map has keys only at members. -/
theorem fin_scc_entries (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun)
    (outC : Noun → List Noun) (nout : Noun → NeedOrd) (envK : CallEnv) (RR : GenRest → Prop) (P : Noun → Prop)
    (S : Noun) (x : GenRest)
    (hRR : ∀ NR MO SC INL SU SU' s f : Noun, RR ⟨cacheN NR MO SC INL SU, s, f⟩ → RR ⟨cacheN NR MO SC INL SU', s, f⟩)
    (hS : ∀ b ∈ r.scc, b ∈ tapList S)
    (hxS : ∀ b ∈ r.scc, ∀ N u, slot? 31 x.cache = some N → getF mugF b N ≠ some (C (A 0) u))
    (DN KIDS SCC CODE LSR JH CACHE0 TOP MAY ORD : Noun)
    (hcall : ∀ (st : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc →
      LoopR r.scc outC nout (QK envK RR P S x) st.ml st.sure ML CACHE →
      MemDoneCallS2 r snd order kids outC nout envK RR P S x st keep DN KIDS (A 0) csiBody SCC CODE LSR JH CACHE0
        b ML CACHE)
    (hfg : ∀ (st : St Noun NeedOrd) (bl : Bell) (ML : Noun) (pes : Option NeedOrd),
      FinGateS2 (envDoneS2 r snd order kids st) snd (memDCtx SCC (C CODE LSR) JH ML (A 0) bl.toNoun)
        (pes.map fun np => (bl, np)))
    (hscc : SccN (cfgRealS2 r snd order kids) SCC) (keep : Bool) (st : St Noun NeedOrd) (ML CA : Noun)
    (hR : LoopRS (cfgRealS2 r snd order kids).scc outC nout (QK envK RR P S x) st.ml st.sure ML CA) :
    ∃ ML' CA', LoopRS (cfgRealS2 r snd order kids).scc outC nout (QK envK RR P S x)
        (final (cfgRealS2 r snd order kids) keep st).ml (final (cfgRealS2 r snd order kids) keep st).sure ML' CA' ∧
      (∀ NARY REST NARYU, CA' = C NARY REST →
        nock (C by.uni.battery (C ML' (C by.battery (C NARY layer2)))) by.uni.battery = some NARYU →
        nock (C fBody (C (C (loob keep) (C ML CA))
          (⟨DN, KIDS, SCC, C CODE LSR, JH, CACHE0, TOP, MAY, ORD⟩ : LoopP).sm)) fBody = some (C ML' (C NARYU REST))) ∧
      MlDone (PassEnt (FinEnt r snd order kids)
          (fun st b => (member (cfgRealS2 r snd order kids) (fun _ => (cfgRealS2 r snd order kids).none) b Mode.done
            keep st).2) st (cfgRealS2 r snd order kids).scc) (cfgRealS2 r snd order kids).scc ML' ∧
      ((∀ k, k ∉ (cfgRealS2 r snd order kids).scc → (final (cfgRealS2 r snd order kids) keep st).ml k = none) →
        ∀ k v, Get ML' k v → PassEnt (FinEnt r snd order kids)
          (fun st b => (member (cfgRealS2 r snd order kids) (fun _ => (cfgRealS2 r snd order kids).none) b Mode.done
            keep st).2) st (cfgRealS2 r snd order kids).scc k v) := by
  have hcallT : ∀ (st : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc → (fun _ => True) st →
      LoopR r.scc outC nout (QK envK RR P S x) st.ml st.sure ML CACHE →
      MemDoneCallS2 r snd order kids outC nout envK RR P S x st keep DN KIDS (A 0) csiBody SCC CODE LSR JH CACHE0
        b ML CACHE := fun st keep b ML CACHE hb _ hR => hcall st keep b ML CACHE hb hR
  have hm := memGate_done_realS2 r snd order kids outC nout envK RR P S x hRR hS hxS DN KIDS (A 0) csiBody SCC CODE
    LSR JH CACHE0 hcallT hfg
  obtain ⟨ML', CA', hR', hgate, hd⟩ := fin_scc_gate (cfgRealS2 r snd order kids) _
    ⟨DN, KIDS, SCC, C CODE LSR, JH, CACHE0, TOP, MAY, ORD⟩ keep (hm keep) hscc st ML CA hR (fun _ _ _ => trivial)
    (PassDone (FinEnt r snd order kids)
      (fun st b => (member (cfgRealS2 r snd order kids) (fun _ => (cfgRealS2 r snd order kids).none) b Mode.done
        keep st).2) st)
    (fun done st b ML CA CHG ML1 CA1 hb hDs hR hJ hn => by
      obtain ⟨ML2, CA2, h1, -, hv⟩ := memDoneEnt_realS2 r snd order kids outC nout envK RR P S x hRR hS hxS DN KIDS
        (A 0) csiBody SCC CODE LSR JH CACHE0 hcallT hfg st keep b ML CA hb hDs hR
      have e := Option.some.inj (hn.symm.trans h1)
      have e2 : ML1 = ML2 := by
        simp only [Noun.cell.injEq] at e
        exact e.2.1
      subst e2
      exact passDone_step hJ hR.1.1.1 hv)
    [] (passDone_nil _ _ _ _)
  have hd' : MlDone (PassEnt (FinEnt r snd order kids)
      (fun st b => (member (cfgRealS2 r snd order kids) (fun _ => (cfgRealS2 r snd order kids).none) b Mode.done
        keep st).2) st (cfgRealS2 r snd order kids).scc) (cfgRealS2 r snd order kids).scc ML' :=
    fun k hk => by
      obtain ⟨v, hg, hw⟩ := hd.2 k (by simpa using hk)
      exact ⟨v, hg, by simpa using hw⟩
  refine ⟨ML', CA', hR', hgate, hd', fun hout k v hv => ?_⟩
  refine mlDone_all hR'.1.1.1 hd' (fun k v hv => ?_) k v hv
  obtain ⟨n, t, hn, -⟩ := hR'.1.1.2.1 k v hv
  refine Classical.byContradiction fun hk => ?_
  rw [hout k hk] at hn
  cases hn

end Compiler
end Formalization
