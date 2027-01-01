import proofs.Sound.Run.RunSoftWalk
import proofs.Sound.Run.RunOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The run of a state with ops in front of its blocks, on a store where an OLD register holds a noun


The principles `blockRest_pre`, `blockRestX_resp`, `blockRestX_pre`, `runSoft_prepB`, `runSoft_tail_prepB`,
`RunS_prepX`, `softX_resp_cut`, `softX_resp_rec` take a property `P` of the store of the code that no write below the
bound `N` breaks (`Stable N P`).  "The register `r` holds the noun" is such a property only when `r` is at or above
`N`: the case of `+kern`, whose register is new.  `+collapse-lazy-atom` hands back an OLD register, and then `P` is
kept because nothing of the state writes `r` ((ONCE)).

`StableX N x P`: no write below `N` that leaves `x` breaks `P`.  Each lemma here is the lemma of the same name without
the `H`, with `StableX` for `Stable` and with what (ONCE) gives: no block has `x` as a parameter or as the destination
of an op (`NoDef.blk`), `x` is the `pro` of no soft call of kind 0 (`NoDef.pro`), no recorded request names `x`
(`NoDef.req`).  The proofs are the proofs of those lemmas, word for word, with the one step that used `Stable` now
reading the write (`runOps_wrote`, `evalPass_get`, `afterCall_wrote`, `cut_get_out`).  This file is written by a
script from those lemmas. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- A property of the code side's store that no write below `N` breaks, when the write leaves the register
`x` as it is. -/
def StableX (N x : Nat) (P : Regs → Prop) : Prop :=
  ∀ a a', P a → Above N a a' → HoonMap.get a' x = HoonMap.get a x → P a'

/-- "The register `x` holds the noun `v`" is kept by every write that leaves `x`. -/
theorem StableX.holds (N x : Nat) (v : Noun) : StableX N x (fun a => read x a = some v) :=
  fun a a' hp _ hx => by show read x a' = some v; rw [read_congr hx]; exact hp

/-- **A block with the ops `K` in front, after its parameters.**  The block `b` names registers below `N` only. -/
theorem blockRest_preH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) (O : Oracle σ) (scry : Noun) (b : Blob)
    (K : List Pole) (hKp : endsPlain K = true) (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (hx : x ∉ b.body.filterMap Opt.aliasDst)
    (rqs rqs' : List Req) (st : σ) (tr : Trace) (a a' : Regs)
    (hE : EntryRel O scry N P K st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin)
      (blockRest O scry b rqs st tr a) (blockRest O scry ⟨b.par, K ++ b.body, b.fin⟩ rqs' st tr a') := by
  unfold blockRest
  unfold EntryRel at hE
  unfold fills at hE
  cases e : List.foldlM fillReq a rqs with
  | none =>
    rw [e] at hE
    rcases hE with h1 | ⟨m2', m3', h1, h2⟩
    · rw [h1]; exact rfl
    · rw [h1]
      simp only [runOps_append_end O scry K hKp, h2, Option.bind_some]
      exact rfl
  | some m2 =>
    rw [e] at hE
    obtain ⟨m2', m3', h1, h2, hA, hPm⟩ := hE
    rw [h1]
    simp only [runOps_append_end O scry K hKp, h2, Option.bind_some]
    rcases (runOps_agree O scry b.body hbody st m2 m3' tr hA).cases with ⟨f1, f2⟩ | ⟨t, c, c', tr1, st1, f1, f2, hC, hV, hV'⟩
    · rw [f1, f2]; trivial
    · rw [f1, f2]
      simp only [Option.bind_some]
      cases t with
      | zero v =>
        have hkx := (runOps_wrote _ _ _ _ _ _ _ _ f2).1 x hx
        exact ORel.mono (fun x x' hx => by rw [hx.1, hx.2]; exact ⟨hC, hP _ _ hPm hV' hkx⟩) (fun _ hj => hj)
          (finStep_agree hC O scry b.fin st1 tr1 hfin)
      | one v => exact rfl
      | two v => exact rfl

/-- **A block with no op in front, with hooks that respect the stores.**  The block names registers below `N`
only. -/
theorem blockRestX_respH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) {J : Jmp → Prop} (O : Oracle σ)
    (scry : Noun) {X X' : Hook σ} {o : Nat} (hX : Hook.Resp N P J X X' o) (b : Blob)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (hx : x ∉ b.body.filterMap Opt.aliasDst)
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
                have hPc : P c' := hP _ _ hP3 hV' ((runOps_wrote _ _ _ _ _ _ _ _ g2).1 x hx)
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

/-- One block of the two codes after its parameters, from `EntryRel` and `HookOK`. -/
theorem blockRestX_preH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) (C : Nat → Prop) (O : Oracle σ) (scry : Noun)
    {X X' : Hook σ} (K : Nat → List Pole) (o : Nat) (hKp : endsPlain (K o) = true) (hX : HookOK N P C K X X' o) (b : Blob)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (hx : x ∉ b.body.filterMap Opt.aliasDst)
    (rqs rqs' : List Req) (st : σ) (tr : Trace) (a a' : Regs)
    (hE : EntryRel O scry N P (K o) st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin ∨ (C j.there ∧ j.args = []))
      (blockRestX O scry X o b rqs st tr a) (blockRestX O scry X' o ⟨b.par, K o ++ b.body, b.fin⟩ rqs' st tr a') := by
  rcases hX with ⟨h1, h2⟩ | ⟨hK, hR⟩
  · rw [blockRestX_inert h1, blockRestX_inert h2]
    exact ORel.mono (fun _ _ h => h) (fun _ h => Or.inl h)
      (blockRest_preH hP O scry b (K o) hKp hbody hfin hx rqs rqs' st tr a a' hE)
  · rw [hK] at hE ⊢
    exact blockRestX_respH hP O scry hR b hbody hfin hx rqs rqs' st tr a a' hE

/-- `runSoft_prep` with the entries compared at blocks only. -/
theorem runSoft_prepBH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) (C : Nat → Prop) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} {X X' : Hook σ} (K : Nat → List Pole)
    (hKp : ∀ x, C x → (HoonMap.get bl x).isSome = true → endsPlain (K x) = true) {rq rq' : List Req}
    (hbl : ∀ o, C o → HoonMap.get bl' o = (HoonMap.get bl o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hreg : ∀ o b, C o → HoonMap.get bl o = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hdef : ∀ o b, C o → HoonMap.get bl o = some b → x ∉ b.par ∧ x ∉ b.body.filterMap Opt.aliasDst)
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
        (blockRestX_preH hP C O scry K j.there (hKp _ hC.1 (by rw [hb]; rfl)) (hXC _ hC.1) b hrb.body hrb.fin (hdef _ b hC.1 hb).2 _ _ st tr a a'
          (hE _ hC.1 (by rw [hb]; rfl) st tr a a' hA' (hP _ _ hR.2 hV' (evalPass_get _ _ _ _ e2 x (hdef _ b hC.1 hb).1))))
      rcases hj' with hj' | ⟨hj', ha⟩
      · exact ⟨hcl j' hj', fun r hr => hrb.fin r (jmpRegs_finRegs hj' r hr)⟩
      · exact ⟨hj', fun r hr => by rw [ha] at hr; cases hr⟩

/-- `runSoft_tail_prep` with the entries compared at blocks only. -/
theorem runSoft_tail_prepBH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) (C : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    (K : Nat → List Pole) {rq rq' : List Req} (t : Nat)
    (hKp : ∀ x, C x ∨ x = t → (HoonMap.get bl x).isSome = true → endsPlain (K x) = true) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hdt : x ∉ bt.body.filterMap Opt.aliasDst)
    (hdef : ∀ o b, C o → HoonMap.get bl o = some b → x ∉ b.par ∧ x ∉ b.body.filterMap Opt.aliasDst)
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
    exact blockRest_preH hP O scry bt (K t) (hKp t (Or.inr rfl) (by rw [hbt]; rfl)) hrt.body hrt.fin hdt _ _ st tr m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runSoft_prepBH hP C K (fun x hx => hKp x (Or.inl hx)) hbl hreg hdef hE hXC st1 a a' tr1 j1 (hsucc j1 hJ)
      (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 hR.2

/-- **The run of a state with ops in front of its blocks and other records of its soft calls**, against the run
of the state without them, from a block `o` without parameters that is no block of a bond: the same, when at every
block the entry of the one side is the entry of the other (`EntryRel`), no soft call is opened, no op is in front
of the block of a bond, and at the block of a bond the hooks of the two states respect the stores. -/
theorem RunS_prepH {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} {x : Nat} (hP : StableX s.g.re x P)
    (hnd : ∀ o b, HoonMap.get (unpM s.g) o = some b → x ∉ b.par ++ Opt.blockDefs b) (K : Nat → List Pole)
    (hKp : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → endsPlain (K x) = true)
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
  refine runSoft_tail_prepBH hP (fun x => x < s.g.bo ∧ rank x < rank o) K o (fun x _ => hKp x) bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (hX o hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_
    (fun e => hnd o bt hbt (by simp only [Opt.blockDefs, List.mem_append]; exact Or.inr (Or.inr e)))
    (fun o b _ hb => ⟨fun e => hnd o b hb (List.mem_append_left _ e),
      fun e => hnd o b hb (by simp only [Opt.blockDefs, List.mem_append]; exact Or.inr (Or.inr e))⟩) ?_ ?_ w.st w.store w.store w.trace hE2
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

/-- A register that is not among `pros` keeps its noun when the parts of a product are stored. -/
theorem storeParts_get : ∀ (pros : List Nat) (vs : List Noun) (m : Regs) (x : Nat), x ∉ pros →
    HoonMap.get (storeParts pros vs m) x = HoonMap.get m x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, m, x, hx => by
    have ih := storeParts_get ps vs (store p v m) x (fun h => hx (List.mem_cons_of_mem _ h))
    have e : storeParts (p :: ps) (v :: vs) m = storeParts ps vs (store p v m) := rfl
    rw [e, ih]
    show HoonMap.get (HoonMap.put m p (some v)) x = HoonMap.get m x
    rw [HoonMap.get_put, ite_eq_right (fun e => hx (by rw [e]; exact List.mem_cons_self))]

/-- **The product of a soft call received in parts writes only the registers of the product** (`afterParts`). -/
theorem afterParts_get {st : σ} {m : Regs} {tr : Trace} {pros : List Nat} {ret : Rets} {ton t : Tone} {a : Regs}
    {tr' : Trace} {st' : σ} (h : afterParts st m tr pros ret ton = some (t, a, tr', st')) (x : Nat)
    (hx : x ∉ pros) : HoonMap.get a x = HoonMap.get m x := by
  cases ton with
  | zero p =>
    simp only [afterParts] at h
    cases hp : ret.parts p with
    | none =>
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
    | some vs =>
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
      exact storeParts_get pros vs m x hx
  | one b =>
    simp only [afterParts, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
  | two b =>
    simp only [afterParts, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]

/-- **The hooks of two states respect stores that agree below `N`** at the block of the bond of a soft call that both
have, up to its recorded requests, when the nouns that the two take apart have the same cuts below `N` (`TakenR
(List.range N)`) and the cut of the second state keeps `P` (`hPf`: the registers that `+sure-require-look` made
for the looks of a record receive nouns, and they are not below `N`). -/
theorem softX_resp_cutH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e e' : SoftCall}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e')
    (hkin : e'.kin = e.kin) (hb : e'.b = e.b) (hnd : e'.ned = e.ned) (hsu : e'.sur = e.sur) (hpr : e'.pros = e.pros)
    (hrt : e'.ret = e.ret) (hou : e'.out = e.out)
    (hT : ∀ a a', Agree N a a' → P a' →
      TakenR (List.range N) e.sur e.b.less (takenAt s rq o e a) (takenAt s' rq' o e' a'))
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → ∀ r ∈ e.pros, r < N)
    (hprx : e.kin = 0 → x ∉ e.pros)
    (hPf : ∀ a' ts' c', takenAt s' rq' o e' a' = some ts' → cutAll e.sur e.b.less ts' = some c' → P a' →
      P (fillTries c'.tries (fillOwn c'.own a')))
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.Resp N P J (softX O scry s rq) (softX O scry s' rq') o := by
  constructor
  · intro a a' hA hPa
    simp only [softX, he, he', softFill, hnd, hsu, hb]
    have hT' := hT a a' hA hPa
    cases ht : takenAt s rq o e a with
    | none =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => trivial
      | some _ => rw [ht'] at hT'; exact hT'.elim
    | some ts =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => rw [ht'] at hT'; exact hT'.elim
      | some ts' =>
        rw [ht'] at hT'
        simp only [Option.map_some]
        have hT'' : CutR (List.range N) (cutAll e.sur e.b.less ts) (cutAll e.sur e.b.less ts') := hT'
        cases hc : cutAll e.sur e.b.less ts with
        | none =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => trivial
          | some _ => rw [hc'] at hT''; exact hT''.elim
        | some c =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => rw [hc'] at hT''; exact hT''.elim
          | some c' =>
            rw [hc'] at hT''
            obtain ⟨h1, h2⟩ := hT''
            simp only [Option.map_some]
            show Agree N _ (fillTries c'.tries (fillOwn c'.own a')) ∧ P _
            refine ⟨?_, hPf a' ts' c' ht' hc' hPa⟩
            rw [h1]
            refine fillTries_agree _ _ _ ?_
            have e1 := fillOwn_ownC (N := N) c.own a
            have e2 := fillOwn_ownC (N := N) c'.own a'
            rw [h2] at e2
            exact (e1.trans (fillOwn_agree _ _ _ hA)).trans e2.symm
  · intro st tr a a' hA hPa
    simp only [softX, he, he', softJump, softKno_congr hkin hb, hnd, hsu, hb, hkin, hpr, hrt, hou]
    have hT' := hT a a' hA hPa
    cases ht : takenAt s rq o e a with
    | none =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => trivial
      | some _ => rw [ht'] at hT'; exact hT'.elim
    | some ts =>
      rw [ht] at hT'
      cases ht' : takenAt s' rq' o e' a' with
      | none => rw [ht'] at hT'; exact hT'.elim
      | some ts' =>
        rw [ht'] at hT'
        simp only [Option.bind_some]
        have hT'' : CutR (List.range N) (cutAll e.sur e.b.less ts) (cutAll e.sur e.b.less ts') := hT'
        cases hc : cutAll e.sur e.b.less ts with
        | none =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => trivial
          | some _ => rw [hc'] at hT''; exact hT''.elim
        | some c =>
          rw [hc] at hT''
          cases hc' : cutAll e.sur e.b.less ts' with
          | none => rw [hc'] at hT''; exact hT''.elim
          | some c' =>
            rw [hc'] at hT''
            obtain ⟨h1, _⟩ := hT''
            simp only [Option.bind_some]
            rw [h1]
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
                        | zero v => exact ⟨rfl, rfl, rfl, ⟨hB, hP _ _ hPa hV' (afterParts_get g2 x (hprx hk0))⟩, hJ hk1⟩
                        | one v => exact rfl
                        | two v => exact rfl
                  · simp only [ite_eq_right hk0]
                    by_cases hk2 : e.kin = 2
                    · simp only [ite_eq_left hk2]
                      exact ⟨rfl, rfl, rfl, ⟨hA, hPa⟩, hJ hk1⟩
                    · simp only [ite_eq_right hk2]; trivial

/-- **The hooks of a state and of a state that has the records `R` more at the call `o`** respect stores that
agree below `N`: when the nouns that the new records and the requests at the labels take apart in the second
state have the cuts of the nouns of the requests at the labels in the first. -/
theorem softX_resp_recH {N x : Nat} {P : Regs → Prop} (hP : StableX N x P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} (hok : StOK s) (hN : s.g.re ≤ N) {rq rq' : List Req} {o : Nat} {e : SoftCall} {R : List Rec}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some { e with req := R ++ e.req })
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hT : ∀ a', P a' → TakenR (List.range N) e.sur e.b.less (pend s rq o)
      ((R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun a => (pend s' rq' o).map fun b => a ++ b))
    (hPN : ∀ a a', P a → HoonMap.get a' x = HoonMap.get a x → P a')
    (hRN : ∀ y ∈ R, x ∉ flattenNeed y.2.1)
    (hreq : ∀ y ∈ e.req, x ∉ flattenNeed y.2.1) (hprx : e.kin = 0 → x ∉ e.pros)
    (hreg' : ∀ q ∈ labs s' rq', x ∉ flattenNeed q.sur.ned)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.Resp N P J (softX O scry s rq) (softX O scry s' rq') o := by
  refine softX_resp_cutH hP O scry he he' rfl rfl rfl rfl rfl rfl rfl ?_
    (fun r hr => Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hN)
    (fun hk r hr => Nat.lt_of_lt_of_le ((hok.soft.pros o e he hk).1 r hr) hN) hprx ?_ J hJ
  · intro a a' hA hPa
    rw [takenAt_eq, takenAt_eq]
    show TakenR _ _ _ _ (((R ++ e.req).reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun x =>
      (pend s' rq' o).map fun b => x ++ b)
    rw [List.reverse_append, mapM_append_opt]
    have e1 : e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a') =
        e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
      refine mapM_congr_mem (fun y hy => ?_)
      have hx' := hok.soft.req o e he y (List.mem_reverse.1 hy)
      unfold takeRec
      rw [unproxy_congr (hcond _ hx'.1), read_agree hA (Nat.lt_of_lt_of_le (unproxy_lt hok hx'.1) hN)]
    rw [e1]
    have hT' := hT a' hPa
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some x0 =>
      simp only [Option.bind_some]
      have e2 : (((R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).map fun b => x0 ++ b).bind fun y =>
          (pend s' rq' o).map fun b => y ++ b) =
          ((some x0).bind fun a => ((R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun a =>
            (pend s' rq' o).map fun b => a ++ b).map fun b => a ++ b) := by
        cases R.reverse.mapM (takeRec (unproxy s'.g.cond) a') with
        | none => rfl
        | some y =>
          cases pend s' rq' o with
          | none => rfl
          | some z => simp [List.append_assoc]
      rw [e2]
      exact TakenR.append (X := some x0) (X' := some x0) (TakenR.refl _ _ _ _) hT'
  · intro a' ts' c' hts' hc' hPa
    refine hPN _ _ hPa (cut_get_out hc' a' x (fun t ht hm => ?_))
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
        · obtain ⟨y, hy, hf⟩ := mapM_mem h1 t ht
          unfold takeRec at hf
          split at hf
          · cases hv : read (unproxy s'.g.cond y.1) a' with
            | none => rw [hv] at hf; cases hf
            | some v =>
              rw [hv] at hf
              simp only [Option.map_some, Option.some.injEq] at hf
              subst hf
              rcases List.mem_append.1 (List.mem_reverse.1 hy) with hy | hy
              · exact hRN y hy hm
              · exact hreq y hy hm
          · cases hf
        · obtain ⟨q, hq, hn⟩ := pend_regs h2 t ht
          rw [hn] at hm
          exact hreg' q hq hm

end Formalization.SkaModel.RunSpec
