import lemmas.RunS.RunSoftCut
import lemmas.RunS.RunSix
import lemmas.RunS.RunBondStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+walk-lazy` with a gate that records at a soft entry (track RN1, 2026-12-15)

At an entry at a soft label the gate of `+kern` puts no op in front of a block: it records the request at the
call of the label (`+soft-ask`), reads the noun through a proxy with the tag of the block of the bond, and
retires the label.  This file has the walk with such a gate.

1. `pend_append`, `pend_one`, `TakenR.one`: the nouns taken apart for the requests at the labels of a call, list
   by list.
2. `runSoft_prepB`, `runSoft_tail_prepB`, `RunS_prepX`: the run of a state with ops in front of its blocks and
   OTHER soft calls records, against the run of the state without them: the same, when at every block of a bond
   the hooks of the two respect the stores.  The entries are compared at blocks only.
3. `softX_resp_rec`: the hooks of a state and of a state that has recorded requests at a call, when the nouns
   that the records take apart have the cuts of the nouns of the requests at the labels.
4. `WkS`: what a walk leaves, with records (`Wk` of `RunMede.lean` and the records `R`), `WkS.append`,
   `WkS.of_wk`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The requests at the labels of a call, list by list -/

theorem mapM_append_opt {α β : Type} (f : α → Option β) (A B : List α) :
    (A ++ B).mapM f = (A.mapM f).bind fun a => (B.mapM f).map fun b => a ++ b := by
  rw [List.mapM_append]
  cases A.mapM f with
  | none => rfl
  | some a =>
    cases B.mapM f with
    | none => rfl
    | some b => rfl

theorem pend_append (s : GenSf TM) (A B : List Req) (o : Nat) :
    pend s (A ++ B) o = (pend s A o).bind fun a => (pend s B o).map fun b => a ++ b := by
  unfold pend
  rw [List.filter_append, mapM_append_opt]

theorem mapM_one {α β : Type} (f : α → Option β) (a : α) : [a].mapM f = (f a).map fun b => [b] := by
  simp only [List.mapM_cons, List.mapM_nil]
  cases f a <;> rfl

theorem pend_one (s : GenSf TM) (q : Req) (o : Nat) :
    pend s [q] o = if atBond s o q = true then (takePend s q).map fun t => [t] else some [] := by
  unfold pend
  by_cases h : atBond s o q = true
  · rw [if_pos h, List.filter_cons_of_pos h, List.filter_nil, mapM_one]
  · rw [if_neg h, List.filter_cons_of_neg h, List.filter_nil]; rfl

theorem cutAll_one (sur : NeedOrd) (k : Sock) (t : Taken) :
    cutAll sur k [t] = (cutOne sur k t).map fun c => ⟨c.own ++ [], c.tries ++ []⟩ := by
  unfold cutAll
  rw [mapM_one]
  cases cutOne sur k t <;> rfl

theorem TakenR.one {cal : List Nat} {sur : NeedOrd} {k : Sock} {t t' : Taken}
    (h : CutR cal (cutOne sur k t) (cutOne sur k t')) : TakenR cal sur k (some [t]) (some [t']) := by
  show CutR cal (cutAll sur k [t]) (cutAll sur k [t'])
  rw [cutAll_one, cutAll_one]
  cases h1 : cutOne sur k t with
  | none =>
    cases h2 : cutOne sur k t' with
    | none => trivial
    | some _ => rw [h1, h2] at h; exact h.elim
  | some c =>
    cases h2 : cutOne sur k t' with
    | none => rw [h1, h2] at h; exact h.elim
    | some c' =>
      rw [h1, h2] at h
      obtain ⟨e1, e2⟩ := h
      exact ⟨by show c'.tries ++ [] = c.tries ++ []; rw [e1],
        by show ownC cal (c'.own ++ []) = ownC cal (c.own ++ []); rw [List.append_nil, List.append_nil, e2]⟩

theorem TakenR.one_nil {cal : List Nat} {sur : NeedOrd} {k : Sock} {t : Taken}
    (h : CutR cal (cutOne sur k t) (some ⟨[], []⟩)) : TakenR cal sur k (some [t]) (some []) := by
  show CutR cal (cutAll sur k [t]) (cutAll sur k [])
  rw [cutAll_one]
  cases h1 : cutOne sur k t with
  | none => rw [h1] at h; exact h.elim
  | some c =>
    rw [h1] at h
    obtain ⟨e1, e2⟩ := h
    exact ⟨by show ([] : List (Nat × Noun × Need)) = c.tries ++ []; rw [List.append_nil]; exact e1,
      by show ownC cal [] = ownC cal (c.own ++ []); rw [List.append_nil]; exact e2⟩

/-! ## 2. The run of a state with ops in front of blocks and other records -/

/-- `runSoft_prep` with the entries compared at blocks only. -/
theorem runSoft_prepB {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} {X X' : Hook σ} (K : Nat → List Pole) {rq rq' : List Req}
    (hbl : ∀ o, C o → HoonMap.get bl' o = (HoonMap.get bl o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hreg : ∀ o b, C o → HoonMap.get bl o = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ o, C o → (HoonMap.get bl o).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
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
        (blockRestX_pre hP C O scry K j.there (hXC _ hC.1) b hrb.body hrb.fin _ _ st tr a a'
          (hE _ hC.1 (by rw [hb]; rfl) st tr a a' hA' (hP _ _ hR.2 hV')))
      rcases hj' with hj' | ⟨hj', ha⟩
      · exact ⟨hcl j' hj', fun r hr => hrb.fin r (jmpRegs_finRegs hj' r hr)⟩
      · exact ⟨hj', fun r hr => by rw [ha] at hr; cases hr⟩

/-- `runSoft_tail_prep` with the entries compared at blocks only. -/
theorem runSoft_tail_prepB {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    (K : Nat → List Pole) {rq rq' : List Req} (t : Nat) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → (HoonMap.get bl x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (hXC : ∀ x, C x → HookOK N P C K X X' x)
    (st : σ) (m a1' : Regs) (tr : Trace)
    (hE2 : EntryRel O scry N P (K t) st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
    runSoft O bl X rq scry st m tr ⟨[], t⟩ = runSoft O bl' X' rq' scry st a1' tr ⟨[], t⟩ := by
  refine runSoft_step_rel (R := fun a a' => Agree N a a' ∧ P a') (J := fun j => j ∈ Opt.getJmps bt.fin)
    (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_
  · rw [stepX_inert (j := ⟨[], t⟩) hXt.1, stepX_inert (j := ⟨[], t⟩) hXt.2, blockStep_nopar O scry _ hpar,
      blockStep_nopar O scry ⟨bt.par, K t ++ bt.body, bt.fin⟩ hpar]
    exact blockRest_pre hP O scry bt (K t) hrt.body hrt.fin _ _ st tr m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runSoft_prepB hP C K hbl hreg hE hXC st1 a a' tr1 j1 (hsucc j1 hJ)
      (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 hR.2

/-- **The run of a state with ops in front of its blocks and other records of its soft calls**, against the run
of the state without them, from a block `o` without parameters that is no block of a bond: the same, when at every
block the entry of the one side is the entry of the other (`EntryRel`), no soft call is opened, no op is in front
of the block of a bond, and at the block of a bond the hooks of the two states respect the stores. -/
theorem RunS_prepX {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → K x = [] ∧ ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.Resp s.g.re P J (softX w.O gul s (L ++ w.frames)) (softX w.O gul s' (L' ++ w.frames)) x)
    (hE : ∀ x, x ≠ o → (HoonMap.get (unpM s.g) x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      w.store ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) w s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prepB hP (fun x => x < s.g.bo ∧ rank x < rank o) K o bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (hX o hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ w.st w.store w.store w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx hbx st tr a a' hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) hbx st tr a a' hA hp
  · intro x hx
    cases he : HoonMap.get s.soft x with
    | none => exact Or.inl ⟨softX_inert he, softX_inert (hX x he)⟩
    | some e =>
      obtain ⟨hK, hRe⟩ := hR x e he
      exact Or.inr ⟨hK, hRe _ (fun hk => ⟨⟨hok.soft.out x e he hk, Nat.lt_trans (hrankS x e he hk) hx.2⟩, rfl⟩)⟩

/-! ## 3. The hooks of a state with other records -/

/-- A recorded request of a soft call: the register that the noun is read from, the need, and the place. -/
abbrev Rec := Nat × Need × Nat × Nat

/-- **The hooks of a state and of a state that has the records `R` more at the call `o`** respect stores that
agree below `N`: when the nouns that the new records and the requests at the labels take apart in the second
state have the cuts of the nouns of the requests at the labels in the first. -/
theorem softX_resp_rec {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} (hok : StOK s) (hN : s.g.re ≤ N) {rq rq' : List Req} {o : Nat} {e : SoftCall} {R : List Rec}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some { e with req := R ++ e.req })
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hT : ∀ a', P a' → TakenR (List.range N) e.sur e.b.less (pend s rq o)
      ((R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun a => (pend s' rq' o).map fun b => a ++ b))
    (hPN : ∀ a a', P a → HoonMap.get a' N = HoonMap.get a N → P a')
    (hRN : ∀ x ∈ R, N ∉ flattenNeed x.2.1)
    (hreg' : ∀ q ∈ labs s' rq', N ∉ flattenNeed q.sur.ned)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.Resp N P J (softX O scry s rq) (softX O scry s' rq') o := by
  refine softX_resp_cut hP O scry he he' rfl rfl rfl rfl rfl rfl ?_
    (fun r hr => Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hN)
    (fun hk => Nat.lt_of_lt_of_le ((hok.soft.regs o e he).2 hk) hN) ?_ J hJ
  · intro a a' hA hPa
    rw [takenAt_eq, takenAt_eq]
    show TakenR _ _ _ _ (((R ++ e.req).reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun x =>
      (pend s' rq' o).map fun b => x ++ b)
    rw [List.reverse_append, mapM_append_opt]
    have e1 : e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a') =
        e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
      refine mapM_congr_mem (fun x hx => ?_)
      have hx' := hok.soft.req o e he x (List.mem_reverse.1 hx)
      unfold takeRec
      rw [unproxy_congr (hcond _ hx'.1), read_agree hA (Nat.lt_of_lt_of_le (unproxy_lt hok hx'.1) hN)]
    rw [e1]
    have hT' := hT a' hPa
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some x =>
      simp only [Option.bind_some]
      have e2 : (((R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).map fun b => x ++ b).bind fun y =>
          (pend s' rq' o).map fun b => y ++ b) =
          ((some x).bind fun a => ((R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun a =>
            (pend s' rq' o).map fun b => a ++ b).map fun b => a ++ b) := by
        cases R.reverse.mapM (takeRec (unproxy s'.g.cond) a') with
        | none => rfl
        | some y =>
          cases pend s' rq' o with
          | none => rfl
          | some z => simp [List.append_assoc]
      rw [e2]
      exact TakenR.append (X := some x) (X' := some x) (TakenR.refl _ _ _ _) hT'
  · intro a' ts' c' hts' hc' hPa
    refine hPN _ _ hPa (cut_get_out hc' a' N (fun t ht hm => ?_))
    rw [takenAt_eq] at hts'
    change ((R ++ e.req).reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind (fun x =>
      (pend s' rq' o).map fun b => x ++ b) = some ts' at hts'
    cases h1 : (R ++ e.req).reverse.mapM (takeRec (unproxy s'.g.cond) a') with
    | none => rw [h1] at hts'; cases hts'
    | some A =>
      cases h2 : pend s' rq' o with
      | none => rw [h1, h2] at hts'; cases hts'
      | some B =>
        rw [h1, h2] at hts'
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hts'
        subst hts'
        rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨x, hx, hf⟩ := mapM_mem h1 t ht
          unfold takeRec at hf
          split at hf
          · cases hv : read (unproxy s'.g.cond x.1) a' with
            | none => rw [hv] at hf; cases hf
            | some v =>
              rw [hv] at hf
              simp only [Option.map_some, Option.some.injEq] at hf
              subst hf
              rcases List.mem_append.1 (List.mem_reverse.1 hx) with hx | hx
              · exact hRN x hx hm
              · exact absurd ((hok.soft.req o e he x hx).2 N hm) (by omega)
          · cases hf
        · obtain ⟨q, hq, hn⟩ := pend_regs h2 t ht
          rw [hn] at hm
          exact hreg' q hq hm

/-! ## 4. What a walk leaves, with records -/

/-- **What a walk over the requests `L` leaves, a soft entry recorded**: `Wk` of `RunMede.lean` for the requests
at blocks, and for the requests at soft labels the records `R o` at each call `o`, newest first, which take
apart nouns with the cuts of the nouns of those requests; the labels of `L` are retired; a new proxy has the tag
of the block of a request, or of the block of the bond of a request at a soft label. -/
structure WkS (N : Nat) (P : Regs → Prop) (Q : Nat → Prop) (s s' : GenSf TM) (L : List Req)
    (K : Nat → List Pole) (R : Nat → List Rec) : Prop where
  prep : Prep K s.g { s'.g with cond := s.g.cond }
  cond_old : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  cond_new : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re ≤ k ∧ k < s'.g.re ∧ e.1 < s'.g.re ∧ ∃ q ∈ L, (Q q.o ∧ HoonMap.get s.g.tags q.o = some e.2) ∨
      ∃ p, HoonMap.get s.sofp q.o = some p ∧ HoonMap.get s.g.tags p.o = some e.2)
  regs : ∀ x, ∀ p ∈ K x, ∀ r ∈ Opt.poleRegs p, r < s'.g.re
  nil : ∀ x, L.filter (·.o == x) = [] → K x = []
  sem : ∀ x, HoonMap.get s.sofp x = none →
    OpsSem N P ((K x).map (renPole (unproxy s'.g.cond))) (L.filter (·.o == x))
  sofp : ∀ l, HoonMap.get s'.sofp l = if l ∈ L.map (·.o) then none else HoonMap.get s.sofp l
  soft : ∀ o, HoonMap.get s'.soft o = (HoonMap.get s.soft o).map fun e => { e with req := R o ++ e.req }
  rnil : ∀ o, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o ≠ o) → R o = []
  rreg : ∀ o, ∀ x ∈ R o, x.1 < s'.g.re ∧ ∀ r ∈ flattenNeed x.2.1, r < s'.g.re
  taken : ∀ o e, HoonMap.get s.soft o = some e → ∀ a', P a' →
    TakenR (List.range N) e.sur e.b.less (pend s L o)
      ((R o).reverse.mapM (takeRec (unproxy s'.g.cond) a'))
  /-- a register of the need of a record is new or a register of a request of `L` (since 2026-12-16 23:20, for
  the clause of SPEC-CASES 7.4 (b)) -/
  rnew : ∀ o, ∀ x ∈ R o, ∀ r ∈ flattenNeed x.2.1, s.g.re ≤ r ∨ ∃ q ∈ L, r ∈ flattenNeed q.sur.ned
  /-- an op put in front defines a register that is no proxy, new or a register of a request of `L` (since
  2026-12-17, for (DEFS)) -/
  dfs : ∀ x, ∀ p ∈ K x, ∀ d, Opt.aliasDst p = some d →
    HoonMap.get s'.g.cond d = none ∧ (s.g.re ≤ d ∨ d ∈ regsOf L)
  /-- (REQ-SHAPE), since 2026-12-21 (run 33): a record at the call `o` is of (ENT-SHAPE) against a need and holds
  no `%lax` when every request of `L` at a soft label of the call is and does -/
  rsh : ∀ o cn, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o →
      ShapeE cn p.node q.sur.ned p.pre ∧ noLax q.sur.ned = true) →
    ∀ x ∈ R o, ShapeE cn x.2.2.1 x.2.1 x.2.2.2 ∧ noLax x.2.1 = true
  /-- (REQ-NODES), since 2026-12-21 (run 33): the nodes of the records at a call are apart, and a node that is
  apart from the node of every soft label of `L` of the call is apart from the node of every record at it -/
  rnd : NodesOK s.sofp → ∀ o, (R o).Pairwise (fun a b => NApart a.2.2.1 b.2.2.1) ∧
    ∀ m, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o → NApart p.node m) →
      ∀ x ∈ R o, NApart x.2.2.1 m
  /-- (BOND-POS), since 2026-12-21 (run 33): a record at the call `o` is at the node 0, or at or under the node
  of a soft label of `L` of the call -/
  rsb : ∀ o, ∀ x ∈ R o, ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧
    (x.2.2.1 = 0 ∨ x.2.2.1 = p.node ∨ (p.node ≠ 0 ∧ under p.node x.2.2.1))
  /-- (REC-W), since 2026-12-22 (run 40): the registers of the needs of the records at a call are distinct, when
  the registers of the requests of `L` are distinct and below `re-gen` -/
  rdis : (regsOf L).Nodup → (∀ r ∈ regsOf L, r < s.g.re) → ∀ o,
    ((R o).reverse.flatMap fun x => flattenNeed x.2.1).Nodup
  /-- (REQ-PRE), since 2026-12-23 (run 43): the prefix of a record is not 0 (`softRel_pre_ne`) -/
  rpre : ∀ o, ∀ x ∈ R o, x.2.2.2 ≠ 0
  /-- (REQ-FITS), since 2026-12-23 (run 43): a record at the call `o` fits (`+soft-fits` accepts it) against
  axes that know no register at or above `re-gen`, when the need of every request of `L` at a soft label of the
  call fits at the place of its label (`look_rec_fits`, `halvesClosed_fits`) -/
  rfit : ∀ o axs, (∀ r, s.g.re ≤ r → axs.lookup r = none) →
    (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o →
      softFits axs p.node p.pre q.sur.ned 1 = some true) →
    ∀ x ∈ R o, softFits axs x.2.2.1 x.2.2.2 x.2.1 1 = some true
  /-- (REQ-NORM), since 2026-12-23 (run 44): the need of a record at the call `o` is normal (`NormT`: no `%pair`
  and no `%both` of two `%none`s) when the need of every request of `L` at a soft label of the call is normal and
  holds no `%lax` (`sureRequireLook_norm`, `halvesClosed_norm`) -/
  rnorm : ∀ o, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o →
      noLax q.sur.ned = true ∧ NormT q.sur.ned) → ∀ x ∈ R o, NormT x.2.1
  /-- (CEL), since 2026-12-23 (track W, for `BlkCel` of `RunBlkCel.lean`; the clause of `Wk`): the ops of the walk
  at a block are guarded among themselves (`OpsCel`; asked only where the state has a block, as in `Wk`), and
  the base of a new proxy is no proxy -/
  cel : (∀ x, (HoonMap.get s.g.blocks x).isSome = true → OpsCel (K x)) ∧
    ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨ HoonMap.get s'.g.cond e.1 = none
  /-- (ONCE), since 2026-12-23 (track W, run two; the clause of `Wk`): the destinations of the ops of the walk
  are distinct inside a block, and across the blocks of the state (`OnceK` of `RunOnceOps.lean`) -/
  once : (∀ x, (HoonMap.get s.g.blocks x).isSome = true → (opDsts (K x)).Nodup) ∧
    ∀ x y r, (HoonMap.get s.g.blocks x).isSome = true → (HoonMap.get s.g.blocks y).isSome = true →
      r ∈ opDsts (K x) → r ∈ opDsts (K y) → x = y

namespace WkS

variable {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
  {R : Nat → List Rec}

theorem re_le (w : WkS N P Q s s' L K R) : s.g.re ≤ s'.g.re := w.prep.re_le

/-- A walk opens no soft call and keeps the callee, the need and the kind of every open one. -/
theorem recK (w : WkS N P Q s s' L K R) : RecK s s' := fun x c' hc' => by
  rw [w.soft x] at hc'
  cases hc0 : HoonMap.get s.soft x with
  | none => rw [hc0] at hc'; cases hc'
  | some c => rw [hc0] at hc'; cases hc'; exact ⟨c, rfl, rfl, rfl, rfl⟩
theorem drop (w : WkS N P Q s s' L K R) : s'.g.drop = s.g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this
theorem tags (w : WkS N P Q s s' L K R) : s'.g.tags = s.g.tags := by
  have := congrArg Gen.tags w.prep.rest; exact this
theorem bo (w : WkS N P Q s s' L K R) : s'.g.bo = s.g.bo := by
  have := congrArg Gen.bo w.prep.rest; exact this

end WkS

/-- (JUMPS) of a walk with records: the walk puts ops in front of blocks and requests in the records of the
soft calls, so every block keeps its terminator and every soft call its `out` and kind. -/
theorem WkS.noJmp {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) {t : Nat} (h : NoJmp s t) :
    NoJmp s' t := by
  refine ⟨fun o b' hb' => ?_, fun o c' hc' hk => ?_⟩
  · have hb'' : HoonMap.get ({ s'.g with cond := s.g.cond } : Gen TM).blocks o = some b' := hb'
    rw [w.prep.blocks o] at hb''
    cases hg : HoonMap.get s.g.blocks o with
    | none => rw [hg] at hb''; cases hb''
    | some b =>
      rw [hg] at hb''
      simp only [Option.map_some, Option.some.injEq] at hb''
      rw [← hb'']; exact h.blk o b hg
  · rw [w.soft] at hc'
    cases hs : HoonMap.get s.soft o with
    | none => rw [hs] at hc'; cases hc'
    | some c =>
      rw [hs] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      exact h.out o c hs hk

/-- (EPI-DOM) of a walk with records: every block keeps its terminator, every call its kind and `out`. -/
theorem WkS.ej {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hok : StOK s) (T : Nat → Prop) :
    EJ s.g.bo s s' T :=
  EJ.finS hok.elt T (fun o => by
      show (HoonMap.get ({ s'.g with cond := s.g.cond } : Gen TM).blocks o).map (·.fin) = _
      rw [w.prep.blocks o]; cases HoonMap.get s.g.blocks o <;> rfl)
    (fun o => by rw [w.soft]; cases HoonMap.get s.soft o <;> rfl)

/-- (BLK-CEL) after a law of the walk with soft labels (track W, 2026-12-23), as `Wk.blkCel`. -/
theorem WkS.blkCel {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List (Nat × Need × Nat × Nat)} (w : WkS N P Q s s' L K R) (hok : StOK s)
    (h : BlkCel s) {s2 : GenSf TM} (eb : s2.g.blocks = s'.g.blocks) (ec : s2.g.cond = s'.g.cond) : BlkCel s2 :=
  h.wk (fun o => by rw [eb]; exact w.prep.blocks o) w.cel.1
    (fun o p hp d hd => by rw [ec]; exact (w.dfs o p hp d hd).1) hok.defs hok.cond
    (fun k hk => by rw [ec]; exact w.cond_old k hk) (fun k e hk => by rw [ec] at hk ⊢; exact w.cel.2 k e hk)

/-! ### The texts (K), (M) of the mono `&` `cel` across the walk with soft labels (run 46, 2026-12-23) -/

/-- A walk that records at soft calls keeps the keys of `soft.gen`. -/
theorem WkS.softNone {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R)
    (hs : ∀ t, HoonMap.get s'.soft t = none) : ∀ t, HoonMap.get s.soft t = none := by
  intro t
  have := w.soft t
  rw [hs t] at this
  cases h0 : HoonMap.get s.soft t with
  | none => rfl
  | some e => rw [h0] at this; cases this

/-- **(K) across a law of the walk with soft labels.** -/
theorem WkS.celKeep {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) {s2 : GenSf TM}
    (eb : s2.g.blocks = s'.g.blocks) : CelKeep s s2 :=
  CelKeep.prep (K := K) (fun o => by rw [eb]; exact w.prep.blocks o) w.cel.1

/-- **(PAR-KEEP) across a law of the walk with records.** -/
theorem WkS.parKeep {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) {s2 : GenSf TM}
    (eb : s2.g.blocks = s'.g.blocks) : ParKeep s s2 :=
  ParKeep.prep (K := K) (fun o => by rw [eb]; exact w.prep.blocks o)

/-- **(M) across a law of the walk with soft labels**, when the block of every request is guarded (a request at a
soft label is at no block: `CelLab.of_sofp`). -/
theorem WkS.monoC {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hok : StOK s) (h : MonoC s)
    {s2 : GenSf TM} (eb : s2.g.blocks = s'.g.blocks) (ec : s2.g.cond = s'.g.cond)
    (hL : ∀ q ∈ L, CelLab s q.o) : MonoC s2 := by
  refine h.prep (K := K) (fun o b r hb hr hn => ?_) (fun o => by rw [eb]; exact w.prep.blocks o) fun o b hb => ?_
  · rw [ec, w.cond_old r (hok.uses o b hb r (List.mem_append_left _ hr))]
    exact hn
  · by_cases hf : L.filter (·.o == o) = []
    · exact Or.inl (w.nil o hf)
    · obtain ⟨q, hqL, hqo⟩ := req_at hf
      have hc := hL q hqL
      rw [hqo] at hc
      exact Or.inr ⟨w.cel.1 o (by rw [hb]; rfl), hc b hb⟩

/-- (BLK-SHAPE) after a law of the walk with soft labels.  Since 2026-12-23 (run 46): the block of every request
is guarded ((G) of the goal that the requests come from), for the field `monoC`. -/
theorem BlkShape.wkS {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List (Nat × Need × Nat × Nat)} (h : BlkShape s) (hok : StOK s)
    (w : WkS N P Q s s' L K R) {s2 : GenSf TM} (eb : s2.g.blocks = s'.g.blocks) (ec : s2.g.cond = s'.g.cond)
    (es : s2.soft = s'.soft) (hL : ∀ q ∈ L, CelLab s q.o) (hfr : DefFresh s (regsOf L)) :
    BlkShape s2 :=
  h.prepB w.prep eb (w.blkCel hok h.cel eb ec)
    (fun hs => w.monoC hok (h.monoC (w.softNone (by rw [← es]; exact hs))) eb ec hL)
    (h.once.ofWalk hok w.prep eb (fun x p hp d hd => (w.dfs x p hp d hd).2) w.once hfr)

/-- Nothing walked. -/
theorem WkS.zero (N : Nat) (P : Regs → Prop) (Q : Nat → Prop) (s : GenSf TM) :
    WkS N P Q s s [] (fun _ => []) (fun _ => []) := by
  refine ⟨Prep.refl s.g, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ p hp => (by cases hp), fun _ _ => rfl,
    fun _ _ => OpsSem.nil N P, fun l => by simp, fun o => ?_, fun _ _ => rfl, fun _ x hx => (by cases hx),
    fun o e _ a' _ => TakenR.refl _ _ _ (some []), fun _ x hx => (by cases hx),
    fun _ p hp => (by cases hp), fun _ _ _ x hx => (by cases hx),
    fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩, fun _ x hx => (by cases hx),
    fun _ _ _ => List.nodup_nil, fun _ x hx => (by cases hx), fun _ _ _ _ x hx => (by cases hx), fun _ _ x hx => (by cases hx),
    ⟨fun _ _ => opsCel_nil, fun _ _ h => Or.inl h⟩, OnceK.nil s.g⟩
  cases HoonMap.get s.soft o <;> rfl

/-- A walk that reads no soft label is a walk with no record. -/
theorem WkS.of_wk {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hno : ∀ q ∈ L, HoonMap.get s.sofp q.o = none) :
    WkS N P Q s ⟨g', s.soft, s.sofp⟩ L K (fun _ => []) := by
  refine ⟨w.prep, w.cond_old, ?_, w.regs, w.nil, fun x _ => w.sem x, fun l => ?_, fun o => ?_, fun _ _ => rfl,
    fun _ x hx => (by cases hx), fun o e _ a' _ => ?_, fun _ x hx => (by cases hx), w.dfs,
    fun _ _ _ x hx => (by cases hx), fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩,
    fun _ x hx => (by cases hx), fun _ _ _ => List.nodup_nil, fun _ x hx => (by cases hx), fun _ _ _ _ x hx => (by cases hx), fun _ _ x hx => (by cases hx),
    w.cel, w.once⟩
  · intro k e hk
    rcases w.cond_new k e hk with h | ⟨a, b, c, q, hq, hQ, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, c, q, hq, Or.inl ⟨hQ, ht⟩⟩
  · by_cases hl : l ∈ L.map (·.o)
    · rw [if_pos hl]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
      exact hno q hq
    · rw [if_neg hl]
  · show HoonMap.get s.soft o = _
    cases HoonMap.get s.soft o <;> rfl
  · have : pend s L o = some [] := by
      unfold pend
      rw [atBond_nil (fun q hq p hp => by rw [hno q hq] at hp; cases hp)]
      rfl
    rw [this]
    exact TakenR.refl _ _ _ (some [])

/-- **Two walks one after the other**, over requests apart in their registers, the second at no soft label of
the first. -/
theorem WkS.append {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s1 s2 : GenSf TM} {L1 L2 : List Req}
    {K1 K2 : Nat → List Pole} {R1 R2 : Nat → List Rec} (h1 : WkS N P Q s s1 L1 K1 R1) (h2 : WkS N P Q s1 s2 L2 K2 R2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hlab : ∀ q ∈ L2, (HoonMap.get s.sofp q.o).isSome = true → q.o ∉ L1.map (·.o))
    (hlt : ∀ r ∈ regsOf L2, r < s.g.re) :
    WkS N P Q s s2 (L1 ++ L2) (fun x => K2 x ++ K1 x) (fun o => R2 o ++ R1 o) := by
  have hsp : ∀ q ∈ L2, HoonMap.get s1.sofp q.o = HoonMap.get s.sofp q.o := by
    intro q hq
    rw [h1.sofp]
    by_cases hm : q.o ∈ L1.map (·.o)
    · rw [if_pos hm]
      cases hs : HoonMap.get s.sofp q.o with
      | none => rfl
      | some p => exact absurd hm (hlab q hq (by rw [hs]; rfl))
    · rw [if_neg hm]
  have hsp' : ∀ l p, HoonMap.get s1.sofp l = some p → HoonMap.get s.sofp l = some p := by
    intro l p hl
    rw [h1.sofp] at hl
    split at hl
    · cases hl
    · exact hl
  refine ⟨h1.prep.trans (h2.prep.recond s.g.cond), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (fun o x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨q, hq, p, hp, ho, hs⟩ := h2.rsb o x hx
        exact ⟨q, List.mem_append_right _ hq, p, hsp' _ _ hp, ho, hs⟩
      · obtain ⟨q, hq, p, hp, ho, hs⟩ := h1.rsb o x hx
        exact ⟨q, List.mem_append_left _ hq, p, hp, ho, hs⟩),
    (fun hnd hlt o => by
      have hnd' : (regsOf L1 ++ regsOf L2).Nodup := by rw [← regsOf_append]; exact hnd
      obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
      have hl1 : ∀ r ∈ regsOf L1, r < s.g.re := fun r hr => hlt r (mem_regsOf_left hr)
      have hl2 : ∀ r ∈ regsOf L2, r < s.g.re := fun r hr => hlt r (mem_regsOf_right hr)
      show ((R2 o ++ R1 o).reverse.flatMap fun x => flattenNeed x.2.1).Nodup
      rw [List.reverse_append, List.flatMap_append]
      refine List.nodup_append.2 ⟨h1.rdis n1 hl1 o,
        h2.rdis n2 (fun r hr => Nat.lt_of_lt_of_le (hl2 r hr) h1.re_le) o, fun a ha b hb hab => ?_⟩
      obtain ⟨x1, hx1, ha1⟩ := List.mem_flatMap.1 ha
      obtain ⟨x2, hx2, hb2⟩ := List.mem_flatMap.1 hb
      have hx1' := List.mem_reverse.1 hx1
      have hx2' := List.mem_reverse.1 hx2
      have alt := (h1.rreg o x1 hx1').2 a ha1
      subst hab
      rcases h1.rnew o x1 hx1' a ha1 with c1 | ⟨q1, hq1, c1⟩
      · rcases h2.rnew o x2 hx2' a hb2 with c2 | ⟨q2, hq2, c2⟩
        · omega
        · have := hl2 a (List.mem_flatMap.2 ⟨q2, hq2, c2⟩); omega
      · rcases h2.rnew o x2 hx2' a hb2 with c2 | ⟨q2, hq2, c2⟩
        · omega
        · exact n3 a (List.mem_flatMap.2 ⟨q1, hq1, c1⟩) a (List.mem_flatMap.2 ⟨q2, hq2, c2⟩) rfl), fun o x hx => (List.mem_append.1 hx).elim (h2.rpre o x) (h1.rpre o x), (fun o axs hnew hL x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h2.rfit o axs (fun r hr => hnew r (Nat.le_trans h1.prep.re_le hr))
          (fun q hq p hp ho => hL q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
      · exact h1.rfit o axs hnew (fun q hq p hp ho => hL q (List.mem_append_left _ hq) p hp ho) x hx), (fun o hL x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h2.rnorm o (fun q hq p hp ho => hL q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
      · exact h1.rnorm o (fun q hq p hp ho => hL q (List.mem_append_left _ hq) p hp ho) x hx),
    ⟨fun x hx => (h2.cel.1 x (by
      have := h1.prep.blocks x
      cases hb : HoonMap.get s.g.blocks x with
      | none => rw [hb] at hx; cases hx
      | some b0 => rw [hb] at this; exact (congrArg Option.isSome this).trans rfl)).append (h1.cel.1 x hx),
      fun k e hk => by
        rcases h2.cel.2 k e hk with h | h
        · rcases h1.cel.2 k e h with h' | h'
          · exact Or.inl h'
          · rcases h1.cond_new k e h with h'' | ⟨_, _, c, _⟩
            · exact Or.inl h''
            · exact Or.inr (by rw [h2.cond_old _ c]; exact h')
        · exact Or.inr h⟩,
    OnceK.append h1.once h2.once (fun x hx => h1.prep.isSome hx) (fun x y r hx hy => by
      obtain ⟨p2, hp2, hd2⟩ := List.mem_filterMap.1 hx
      obtain ⟨p1, hp1, hd1⟩ := List.mem_filterMap.1 hy
      have a := h1.regs y p1 hp1 r (aliasDst_mem hd1)
      rcases (h2.dfs x p2 hp2 r hd2).2 with b | b
      · omega
      · rcases (h1.dfs y p1 hp1 r hd1).2 with c | c
        · have := hlt r b; omega
        · simp only [regsOf, List.mem_flatMap] at b c
          obtain ⟨q, hq, hrq⟩ := c
          obtain ⟨e, he, hre⟩ := b
          exact hap q hq e he r hrq hre)⟩
  rotate_left 11
  · intro x p hp d hd
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨a, b⟩ := h2.dfs x p hp d hd
      exact ⟨a, b.elim (fun h => Or.inl (Nat.le_trans h1.re_le h)) (fun h => Or.inr (mem_regsOf_right h))⟩
    · obtain ⟨a, b⟩ := h1.dfs x p hp d hd
      exact ⟨by rw [h2.cond_old d (h1.regs x p hp d (aliasDst_mem hd))]; exact a, b.imp id mem_regsOf_left⟩
  · intro o cn hL x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h2.rsh o cn (fun q hq p hp ho => hL q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
    · exact h1.rsh o cn (fun q hq p hp ho => hL q (List.mem_append_left _ hq) p hp ho) x hx
  · intro hN o
    have hN1 : NodesOK s1.sofp := hN.sub hsp'
    obtain ⟨a1, b1⟩ := h1.rnd hN o
    obtain ⟨a2, b2⟩ := h2.rnd hN1 o
    refine ⟨List.pairwise_append.2 ⟨a2, a1, fun x2 hx2 x1 hx1 => ?_⟩, fun m hm x hx => ?_⟩
    · refine b2 x1.2.2.1 (fun q hq p hp ho =>
        NApart.symm (b1 p.node (fun q1 hq1 p1 hp1 ho1 => ?_) x1 hx1)) x2 hx2
      refine hN q1.o q.o p1 p hp1 (hsp' _ _ hp) (fun e => ?_) (ho1.trans ho.symm)
      have hno : HoonMap.get s1.sofp q.o = none := by
        rw [h1.sofp, if_pos (List.mem_map.2 ⟨q1, hq1, e⟩)]
      rw [hno] at hp; cases hp
    · rcases List.mem_append.1 hx with hx | hx
      · exact b2 m (fun q hq p hp ho => hm q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
      · exact b1 m (fun q hq p hp ho => hm q (List.mem_append_left _ hq) p hp ho) x hx
  · intro k hk
    rw [h2.cond_old k (Nat.lt_of_lt_of_le hk h1.re_le), h1.cond_old k hk]
  · intro k e hk
    rcases h2.cond_new k e hk with h | ⟨a, b, c, q, hq, hQ⟩
    · rcases h1.cond_new k e h with h' | ⟨a, b, c, q, hq, hQ⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, Nat.lt_of_lt_of_le b h2.re_le, Nat.lt_of_lt_of_le c h2.re_le, q,
          List.mem_append.2 (Or.inl hq), hQ⟩
    · refine Or.inr ⟨Nat.le_trans h1.re_le a, b, c, q, List.mem_append.2 (Or.inr hq), ?_⟩
      rcases hQ with ⟨hQ, ht⟩ | ⟨p, hp, ht⟩
      · exact Or.inl ⟨hQ, by rw [← h1.tags]; exact ht⟩
      · exact Or.inr ⟨p, hsp' _ _ hp, by rw [← h1.tags]; exact ht⟩
  · intro x p hp r hr
    rcases List.mem_append.1 hp with hp | hp
    · exact h2.regs x p hp r hr
    · exact Nat.lt_of_lt_of_le (h1.regs x p hp r hr) h2.re_le
  · intro x hx
    rw [List.filter_append, List.append_eq_nil_iff] at hx
    show K2 x ++ K1 x = []
    rw [h1.nil x hx.1, h2.nil x hx.2]; rfl
  · intro x hx
    rw [List.filter_append, List.map_append]
    have e : (K1 x).map (renPole (unproxy s2.g.cond)) = (K1 x).map (renPole (unproxy s1.g.cond)) :=
      List.map_congr_left fun p hp => renPole_congr _ _ p fun r hr =>
        unproxy_congr (h2.cond_old r (h1.regs x p hp r hr))
    rw [e]
    have hx1 : HoonMap.get s1.sofp x = Option.none := by
      rw [h1.sofp]; split
      · rfl
      · exact hx
    exact @OpsSem.append _ _ N P _ _ _ _ (h1.sem x hx) (h2.sem x hx1)
      (fun q hq e he => hap q (List.mem_filter.1 hq).1 e (List.mem_filter.1 he).1)
  · intro l
    rw [h2.sofp, h1.sofp, List.map_append]
    by_cases a : l ∈ L1.map (·.o) <;> by_cases b : l ∈ L2.map (·.o) <;> simp [a, b]
  · intro o
    rw [h2.soft, h1.soft]
    cases HoonMap.get s.soft o with
    | none => rfl
    | some e => simp [List.append_assoc]
  · intro o ho
    show R2 o ++ R1 o = []
    rw [h1.rnil o (fun q hq => ho q (List.mem_append.2 (Or.inl hq))),
      h2.rnil o (fun q hq p hp => ho q (List.mem_append.2 (Or.inr hq)) p (hsp' _ _ hp))]
    rfl
  · intro o x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h2.rreg o x hx
    · exact ⟨Nat.lt_of_lt_of_le (h1.rreg o x hx).1 h2.re_le,
        fun r hr => Nat.lt_of_lt_of_le ((h1.rreg o x hx).2 r hr) h2.re_le⟩
  · intro o e he a' hPa
    show TakenR _ _ _ (pend s (L1 ++ L2) o) ((R2 o ++ R1 o).reverse.mapM (takeRec (unproxy s2.g.cond) a'))
    rw [pend_append, List.reverse_append, mapM_append_opt]
    have e1 : (R1 o).reverse.mapM (takeRec (unproxy s2.g.cond) a') =
        (R1 o).reverse.mapM (takeRec (unproxy s1.g.cond) a') := by
      refine mapM_congr_mem (fun x hx => ?_)
      unfold takeRec
      rw [unproxy_congr (h2.cond_old _ (h1.rreg o x (List.mem_reverse.1 hx)).1)]
    rw [e1, ← pend_congr hsp o]
    have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    exact TakenR.append (h1.taken o e he a' hPa) (h2.taken o _ he1 a' hPa)
  · intro o x hx r hr
    rcases List.mem_append.1 hx with hx | hx
    · rcases h2.rnew o x hx r hr with h | ⟨q, hq, hrq⟩
      · exact Or.inl (Nat.le_trans h1.re_le h)
      · exact Or.inr ⟨q, List.mem_append_right _ hq, hrq⟩
    · rcases h1.rnew o x hx r hr with h | ⟨q, hq, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_append_left _ hq, hrq⟩

/-- **(BOND-POS) is kept by a walk that records** (`kern_gate_soft`, `collapse_gate_soft`; thirty-third run):
the walk puts no op in front of the block of a bond (its ops go in front of the blocks of the requests, `WkS.nil`,
and the block of a request is no block of a bond, `hnb`), and every record is at or under the node of a label of
the walk of its call (`WkS.rsb`). -/
theorem WkS.bondPos {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (W : WkS N P Q s s' L K R) (hB : BondPos s) (al : BAlg) (hok : StOK s)
    (hnb : ∀ q ∈ L, HoonMap.get s.soft q.o = none) : BondPos s' := by
  have hsub : ∀ o, ∀ x ∈ R o, ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ Sub p.node x.2.2.1 := by
    intro o x hx
    obtain ⟨q, hq, p, hp, ho, hs⟩ := W.rsb o x hx
    refine ⟨q, hq, p, hp, ho, ?_⟩
    rcases hs with e | e | h'
    · exact Or.inl e
    · rw [e]; exact al.subRefl _
    · exact Or.inr h'
  have old : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c' = { c with req := R o ++ c.req } := by
    intro o c' hc'
    rw [W.soft o] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c => rw [hc] at hc'; cases hc'; exact ⟨c, rfl, rfl⟩
  refine hB.stepRaw al hok W.cond_old ?_ ?_ ?_
  · intro o c' hc'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    refine ⟨c, hc, rfl, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, _, p, hp, hpo, hs⟩ := hsub o q hq
      exact Or.inr ⟨q0.o, p, hp, hpo, hs⟩
    · exact Or.inl hq
  · intro l' p' hl'
    rw [W.sofp l'] at hl'
    by_cases hm : l' ∈ L.map (·.o)
    · rw [if_pos hm] at hl'; cases hl'
    · rw [if_neg hm] at hl'; exact ⟨l', p', hl', rfl, al.subRefl _⟩
  · intro o c' hc' b' hb'
    obtain ⟨c, hc, _⟩ := old o c' hc'
    have hK : K o = [] := W.nil o (List.filter_eq_nil_iff.2 fun q hq hqo => by
      have e : q.o = o := by simpa using hqo
      have := hnb q hq
      rw [e, hc] at this; cases this)
    have hb'' : HoonMap.get s'.g.blocks o = (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ :=
      W.prep.blocks o
    rw [hb'', hK] at hb'
    cases hb0 : HoonMap.get s.g.blocks o with
    | none => rw [hb0] at hb'; cases hb'
    | some b =>
      rw [hb0] at hb'
      cases hb'
      exact ⟨b, [], rfl, rfl, fun op hop => by cases hop⟩

end Formalization.SkaModel.RunSpec
