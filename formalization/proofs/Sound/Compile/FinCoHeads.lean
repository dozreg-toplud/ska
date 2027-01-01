import proofs.Sound.Run.RunCoSoft
import proofs.Sound.Run.RunMedeSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The run of a state with ops in front of its blocks, when the head of a call sets what its bond reads

For `+coerce-lazy` at an entry at a soft label whose noun came in parts: `+whole-pre` conses it, the conses go
in front of the HEAD block of the call of the label, and the records at the call read the consed registers at
the block of the bond.  A property `P` of the code side's store that holds at every block cannot say that a
consed register is set; what holds at the block of a bond `x` beside `P` is `PB x`, and the head of the call
establishes it.  The block of a bond is entered from the head of its call only (`SoftDom.predU`).

1. `runSoft_headsP`: `runSoft_prepKB` of `proofs/Sound/Run/RunCoSoft.lean` with `PB x` at the blocks of bonds
   and `Pout x` behind the ops of every other block (as `runSoft_heads` of `RunMedeSoft.lean`, which has no
   `P` for all blocks).
2. `runSoft_tail_headsP`: from a block without parameters, the two sides on stores of their own.
3. `RunS_prepKH`: `RunS_prepK2` in that form.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **The run of a code with ops `K` in front of its blocks against the run of the code without them**, on
stores that agree below `N`, the store of the code with the ops meeting `P` at every block and `PB x` at the
block of a bond `x`: at a block `x` that is no block of a bond the hooks do nothing and the ops `K x` meet the
requests at `x` and leave `Pout x`; a jump from `x` to the block of a bond `y` carries `Pout x` to `PB y`; at
the block of a bond the hooks respect the stores up to `K y` on stores that meet `P` and `PB y`, and no jump
leaves it for the block of a bond. -/
theorem runSoft_headsP {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C B : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} (K : Nat → List Pole)
    (hKp : ∀ x, C x → (HoonMap.get bl x).isSome = true → endsPlain (K x) = true) {rq rq' : List Req}
    (PB Pout : Nat → Regs → Prop) (hPB : ∀ x, Stable N (PB x)) (hPout : ∀ x, Stable N (Pout x))
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hsucc : ∀ x b, C x → ¬ B x → HoonMap.get bl x = some b → ∀ j ∈ Opt.getJmps b.fin, B j.there →
      ∀ m, Pout x m → PB j.there m)
    (hE : ∀ x, C x → ¬ B x → (HoonMap.get bl x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree N a a' → P a' →
      EntryRel O scry N (fun m => P m ∧ Pout x m) (K x) st tr (fills a (rq.filter (·.o == x))) a'
        (rq'.filter (·.o == x)))
    (hX : ∀ x, C x → ¬ B x → X.Inert x ∧ X'.Inert x)
    (hXB : ∀ x, C x → B x → Hook.RespK O scry N (fun m => P m ∧ PB x m)
      (fun j => C j.there ∧ j.args = [] ∧ ¬ B j.there) (K x) X X' x)
    (hEB : ∀ x, C x → B x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' → PB x a' →
      EntryRel O scry N (fun m => P m ∧ PB x m) [] st tr (fills a (rq.filter (·.o == x))) a'
        (rq'.filter (·.o == x)))
    (hBs : ∀ x b, C x → B x → HoonMap.get bl x = some b → ∀ j ∈ Opt.getJmps b.fin, ¬ B j.there)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hj : C j.there) (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (hA : Agree N m m') (hPm : P m') (hPj : B j.there → PB j.there m') :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j := by
  have hS1 : ∀ x, Stable N (fun m => P m ∧ PB x m) := fun x a a' h hab =>
    ⟨hP a a' h.1 hab, hPB x a a' h.2 hab⟩
  have hS2 : ∀ x, Stable N (fun m => P m ∧ Pout x m) := fun x a a' h hab =>
    ⟨hP a a' h.1 hab, hPout x a a' h.2 hab⟩
  refine runSoft_sim2 (fun a i a' i' => i' = i ∧ C i.there ∧ (∀ r ∈ i.args.filterMap id, r < N) ∧ Agree N a a' ∧
    P a' ∧ (B i.there → PB i.there a')) ?_ st m m' tr j j ⟨rfl, hj, hja, hA, hPm, hPj⟩
  intro a i a' i' hQ st tr
  obtain ⟨e, hC, hia, hA, hPa, hPi⟩ := hQ
  rw [e, hbl _ hC]
  cases hb : HoonMap.get bl i.there with
  | none => trivial
  | some b =>
    obtain ⟨hrb, hcl⟩ := hreg _ b hC hb
    simp only [Option.map_some, Option.bind_some]
    rw [stepX_rest, stepX_rest]
    by_cases hB : B i.there
    · have hP0 := hPi hB
      rcases (evalPass_agree i.args b.par a a' hA hia hrb.par).cases with ⟨e1, e2⟩ | ⟨c, c', e1, e2, hA', _, hV'⟩
      · rw [e1, e2]; trivial
      · rw [e1, e2]
        have h := blockRestX_respK (hS1 _) O scry (hKp _ hC (by rw [hb]; rfl)) (hXB _ hC hB) b hrb.body hrb.fin _ _ st tr c c'
          (hEB _ hC hB st tr c c' hA' (hP _ _ hPa hV') ((hPB _) _ _ hP0 hV'))
        refine ORel.toQ (fun m1 j1 m1' hR hJ => ⟨rfl, ?_, ?_, hR.1, hR.2.1, fun hb1 => ?_⟩) h
        · rcases hJ with hJ | hJ
          · exact hcl j1 hJ
          · exact hJ.1
        · rcases hJ with hJ | hJ
          · exact fun r hr => hrb.fin r (jmpRegs_finRegs hJ r hr)
          · intro r hr; rw [hJ.2.1] at hr; cases hr
        · rcases hJ with hJ | hJ
          · exact absurd hb1 (hBs _ b hC hB hb j1 hJ)
          · exact absurd hb1 hJ.2.2
    · rcases (evalPass_agree i.args b.par a a' hA hia hrb.par).cases with ⟨e1, e2⟩ | ⟨c, c', e1, e2, hA', _, hV'⟩
      · rw [e1, e2]; trivial
      · rw [e1, e2]
        have h := blockRestX_pre (hS2 i.there) (fun _ => False) O scry K i.there (hKp _ hC (by rw [hb]; rfl))
          (Or.inl (hX _ hC hB)) b hrb.body hrb.fin _ _ st tr c c' (hE _ hC hB (by rw [hb]; rfl) st tr c c' hA' (hP _ _ hPa hV'))
        refine ORel.toQ (fun m1 j1 m1' hR hJ => ?_) h
        rcases hJ with hJ | hJ
        · exact ⟨rfl, hcl j1 hJ, fun r hr => hrb.fin r (jmpRegs_finRegs hJ r hr), hR.1, hR.2.1,
            fun hb1 => hsucc _ b hC hB hb j1 hJ hb1 _ hR.2.2⟩
        · exact hJ.1.elim

/-- `runSoft_headsP` from a block `t` without parameters that is no block of a bond, the two sides on stores of
their own that the entry at `t` relates. -/
theorem runSoft_tail_headsP {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C B : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} (K : Nat → List Pole) {rq rq' : List Req}
    (PB Pout : Nat → Regs → Prop) (hPB : ∀ x, Stable N (PB x)) (hPout : ∀ x, Stable N (Pout x))
    (t : Nat) (hKp : ∀ x, C x ∨ x = t → (HoonMap.get bl x).isSome = true → endsPlain (K x) = true) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hsuccT : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hsuccB : ∀ j ∈ Opt.getJmps bt.fin, B j.there → ∀ m, Pout t m → PB j.there m)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hsucc : ∀ x b, C x → ¬ B x → HoonMap.get bl x = some b → ∀ j ∈ Opt.getJmps b.fin, B j.there →
      ∀ m, Pout x m → PB j.there m)
    (hE : ∀ x, C x → ¬ B x → (HoonMap.get bl x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree N a a' → P a' →
      EntryRel O scry N (fun m => P m ∧ Pout x m) (K x) st tr (fills a (rq.filter (·.o == x))) a'
        (rq'.filter (·.o == x)))
    (hX : ∀ x, C x → ¬ B x → X.Inert x ∧ X'.Inert x)
    (hXB : ∀ x, C x → B x → Hook.RespK O scry N (fun m => P m ∧ PB x m)
      (fun j => C j.there ∧ j.args = [] ∧ ¬ B j.there) (K x) X X' x)
    (hEB : ∀ x, C x → B x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' → PB x a' →
      EntryRel O scry N (fun m => P m ∧ PB x m) [] st tr (fills a (rq.filter (·.o == x))) a'
        (rq'.filter (·.o == x)))
    (hBs : ∀ x b, C x → B x → HoonMap.get bl x = some b → ∀ j ∈ Opt.getJmps b.fin, ¬ B j.there)
    (st : σ) (m a1' : Regs) (tr : Trace)
    (hE2 : EntryRel O scry N (fun m => P m ∧ Pout t m) (K t) st tr (fills m (rq.filter (·.o == t))) a1'
      (rq'.filter (·.o == t))) :
    runSoft O bl X rq scry st m tr ⟨[], t⟩ = runSoft O bl' X' rq' scry st a1' tr ⟨[], t⟩ := by
  have hS2 : Stable N (fun m => P m ∧ Pout t m) := fun a a' h hab =>
    ⟨hP a a' h.1 hab, hPout t a a' h.2 hab⟩
  refine runSoft_step_rel (R := fun a a' => Agree N a a' ∧ P a' ∧ Pout t a') (J := fun j => j ∈ Opt.getJmps bt.fin)
    (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_
  · rw [stepX_inert (j := ⟨[], t⟩) hXt.1, stepX_inert (j := ⟨[], t⟩) hXt.2, blockStep_nopar O scry _ hpar,
      blockStep_nopar O scry ⟨bt.par, K t ++ bt.body, bt.fin⟩ hpar]
    exact blockRest_pre hS2 O scry bt (K t) (Or.inl (hKp t (Or.inr rfl) (by rw [hbt]; rfl))) hrt.body hrt.fin _ _ st tr
      m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runSoft_headsP hP C B K (fun x hx => hKp x (Or.inl hx)) PB Pout hPB hPout hbl hreg hsucc hE hX hXB hEB hBs
      st1 a a' tr1 j1
      (hsuccT j1 hJ) (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 hR.2.1
      (fun hb1 => hsuccB j1 hJ hb1 a' hR.2.2)

/-- **The run of a state with ops `K` in front of its blocks and other records of its soft calls, from the
store `m'`**, against the run of the state without them from the store of the world, from a block `o` without
parameters that is no block of a bond, when the code side's store meets `P` at every block and `PB x` at the
block of the bond `x`, which the ops in front of the head of the call of `x` establish.  As `RunS_prepK2` of
`proofs/Sound/Run/RunCoSoft.lean`; (DOM) of the state says that the block of a bond is entered from the head
of its call only.  The ops in front of a block end plain (`hKp`). -/
theorem RunS_prepKH {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hKp : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → endsPlain (K x) = true) (PB : Nat → Regs → Prop)
    (hPB : ∀ x, Stable s.g.re (PB x))
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (m' : Regs) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.RespK w.O gul s.g.re (fun m => P m ∧ PB x m) J (K x) (softX w.O gul s (L ++ w.frames))
        (softX w.O gul s' (L' ++ w.frames)) x)
    (hE : ∀ x, x ≠ o → HoonMap.get s.soft x = none → (HoonMap.get (unpM s.g) x).isSome = true →
      ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re (fun m => P m ∧ ∀ y e, HoonMap.get s.soft y = some e → e.head = x → PB y m)
        (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a' ((L' ++ w.frames).filter (·.o == x)))
    (hEB : ∀ x e, HoonMap.get s.soft x = some e → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree s.g.re a a' → P a' → PB x a' →
      EntryRel w.O gul s.g.re (fun m => P m ∧ PB x m) [] st tr
        (fills a ((L ++ w.frames).filter (·.o == x))) a' ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re (fun m => P m ∧ ∀ y e, HoonMap.get s.soft y = some e → e.head = o → PB y m)
      (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o))) m'
      ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) { w with store := m' } s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have hdom : SoftDom s := hok.dom
  have hnB : ∀ x, ¬ (HoonMap.get s.soft x).isSome = true → HoonMap.get s.soft x = none := by
    intro x h
    cases hs : HoonMap.get s.soft x with
    | none => rfl
    | some e => rw [hs] at h; exact absurd rfl h
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_headsP hP (fun x => x < s.g.bo ∧ rank x < rank o)
    (fun x => (HoonMap.get s.soft x).isSome = true) K PB
    (fun x m => ∀ y e, HoonMap.get s.soft y = some e → e.head = x → PB y m) hPB
    (fun x a a' h hab y e he hh => hPB y a a' (h y e he hh) hab) o (fun x _ => hKp x) bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (hX o hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    ?_ (fun x _ => hunp x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ w.st w.store m' w.trace hE2
  · intro j hj hjB m hm
    cases hc : HoonMap.get s.soft j.there with
    | none => rw [hc] at hjB; cases hjB
    | some c => exact hm j.there c hc (hdom.predU o bt hbt j hj c hc).1
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x b _ _ hb j hj hjB m hm
    cases hc : HoonMap.get s.soft j.there with
    | none => rw [hc] at hjB; cases hjB
    | some c => exact hm j.there c hc (hdom.predU x b hb j hj c hc).1
  · intro x hx hB hbx st tr a a' hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) (hnB x hB) hbx st tr a a' hA hp
  · intro x hx hB
    exact ⟨softX_inert (hnB x hB), softX_inert (hX x (hnB x hB))⟩
  · intro x hx hB
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hB; cases hB
    | some e =>
      refine hR x e he _ (fun hk => ⟨⟨hok.soft.out x e he hk, Nat.lt_trans (hrankS x e he hk) hx.2⟩, rfl, fun h => ?_⟩)
      have h' : (HoonMap.get s.soft e.out).isSome = true := h
      rw [hdom.out x e he hk] at h'
      cases h'
  · intro x hx hB st tr a a' hA hp hpb
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hB; cases hB
    | some e => exact hEB x e he st tr a a' hA hp hpb
  · intro x b _ hxB hb j hj hjB
    cases hc : HoonMap.get s.soft j.there with
    | none => rw [hc] at hjB; cases hjB
    | some c =>
      have := (hdom.predU x b hb j hj c hc).2
      rw [this] at hxB
      cases hxB

end Formalization.SkaModel.RunSpec
