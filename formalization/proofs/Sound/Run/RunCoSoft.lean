import proofs.Sound.Run.RunSoftRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The run of a state with ops in front of its blocks, the blocks of bonds too, on a store of its own


For `+coerce-lazy` at an entry at a soft label: the gate records requests at the call of the
label (`+soft-ask`), puts MOVES in front of the block of the bond of the call, and does not retire the label.
The code side runs on the store of the registers of `ned-final` (a property `P` of the store that no write
below `re-gen` breaks), the other side on the store of the world, under the requests of the need.

1. `softX_respKRG`: `softX_respKR` of `RunMedeSoft.lean` with any ops `K` that do, on the stores of `P`, what
   writing the nouns `KB` does (there: the immediates `immOps KB`).  The proof is that proof.
2. `runSoft_prepKB`, `runSoft_tail_prepKB`: `runSoft_prepB`, `runSoft_tail_prepB` of `RunSoftWalk.lean` where at
   the block of a bond the hooks respect the stores up to the ops in front of it (`Hook.RespK`).
3. `RunS_prepK2`: the run of the state with the ops and the records, from the store `m'`, against the run of
   the state without them from the store of the world.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The hooks at the block of a bond: records, and ops that write some of the nouns -/

/-- A successful sequence of register writes, including construction of cells. -/
def Writes (K : List Pole) (m m' : Regs) : Prop :=
  ∀ (τ : Type) (O : Oracle τ) (scry : Noun) (st : τ) (tr : Trace),
    runOps O scry st m tr K = some (Tone.zero (A 0), m', tr, st)

theorem Writes.nil (m : Regs) : Writes [] m m := fun _ _ _ _ _ => rfl

theorem Writes.of_lopS {K : List Pole} {m a : Regs} (h : lopS K m = some a) : Writes K m a :=
  fun _ O sc st tr => runOps_lopS O sc st tr K m a h

theorem Writes.append {K J : List Pole} {m a b : Regs} (h : Writes K m a) (h' : Writes J a b) :
    Writes (K ++ J) m b := by
  intro τ O sc st tr
  rw [runOps_append, h τ O sc st tr]
  exact h' τ O sc st tr

/-- **The hooks of two states at the block of the bond of a soft call**, the first with the nouns `G` among the
requests at its labels, the second without them, with the records `R` more at the call and the ops `K` in front
of the body of the block, which on a store of `P` write the nouns `KB`: when the cut of the recorded nouns is
that of `G` up to `KB` (`CutRel`), on every store that meets `P`. -/
theorem softX_respKRG {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall} {KB : List (Nat × Noun)} {K : List Pole}
    {G : List Taken}
    {R : List Rec}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some { e with req := R ++ e.req })
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1)
    (hp : pend s rq o = (pend s' rq' o).map fun L => G ++ L)
    (hsrc : ∀ x ∈ e.req, unproxy s.g.cond x.1 < N)
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → e.pro < N)
    (hreq : ∀ x ∈ e.req, ∀ r ∈ flattenNeed x.2.1, r < N)
    (hpend : ∀ ts, pend s' rq' o = some ts → ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N)
    (hGN : ∀ x, TReg G x → x < N)
    (hR : ∀ a', P a' → ∃ AR, R.reverse.mapM (takeRec (unproxy s'.g.cond) a') = some AR ∧
      (∀ x, TReg AR x → TReg G x ∨ N ≤ x) ∧
      CutRel (List.range N) KB (cutAll e.sur e.b.less G) (cutAll e.sur e.b.less AR))
    (hKB : ∀ q ∈ KB, TReg G q.1 ∨ N ≤ q.1)
    (hK : ∀ m, P m → Writes K m (wr KB m))
    (hPK : ∀ m, P m → P (wr KB m))
    (hPR : ∀ m y v, P m → (∃ z ∈ R, y ∈ flattenNeed z.2.1) → P (HoonMap.put m y (some v)))
    (hGr : ∀ x, TReg G x → ∀ y ∈ e.req, x ∉ flattenNeed y.2.1)
    (hGp : ∀ ts, pend s' rq' o = some ts → ∀ x, TReg G x → ¬ TReg ts x)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.RespK O scry N P J K (softX O scry s rq) (softX O scry s' rq') o := by
  have hrec : ∀ a a', Agree N a a' → e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a') =
      e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
    intro a a' hA
    refine mapM_congr_mem (fun x hx => ?_)
    unfold takeRec
    rw [hu x (List.mem_reverse.1 hx), read_agree hA (hsrc x (List.mem_reverse.1 hx))]
  have hsb : ∀ a', takenAt s' rq' o { e with req := R ++ e.req } a' =
      ((e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun x =>
        (R.reverse.mapM (takeRec (unproxy s'.g.cond) a')).map fun y => x ++ y).bind fun x =>
          (pend s' rq' o).map fun b => x ++ b := by
    intro a'
    rw [takenAt_eq]
    show (((R ++ e.req).reverse.mapM (takeRec (unproxy s'.g.cond) a')).bind fun x =>
      (pend s' rq' o).map fun b => x ++ b) = _
    rw [List.reverse_append, mapM_append_opt]
  constructor
  · intro st tr a a' hA hPa
    obtain ⟨AR, hAR, hARr, hcr⟩ := hR a' hPa
    simp only [softX, he, he', softFill]
    rw [hsb, takenAt_eq, hrec a a' hA, hp, hAR]
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases hRr : pend s' rq' o with
      | none => trivial
      | some Rr =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, cutAll_append]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcG : cutAll e.sur e.b.less G with
          | none =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => trivial
            | some _ => rw [hcAR] at hcr; exact hcr.elim
          | some cG =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => rw [hcAR] at hcr; exact hcr.elim
            | some cAR =>
              rw [hcAR] at hcr
              obtain ⟨ht, ho, hk⟩ := hcr
              cases hcR : cutAll e.sur e.b.less Rr with
              | none => trivial
              | some cR =>
                simp only [Option.map_some, Option.bind_some]
                refine ⟨_, A 0, hK _ ?hPf σ O scry st tr, ?hAg, hPK _ ?hPf⟩
                case hAg =>
                  rw [ht]
                  have hAr : ∀ x, TReg A1 x → x < N ∧ ¬ TReg G x := by
                    intro x ⟨t, htt, hx⟩
                    obtain ⟨y, hy, hn⟩ := takeRec_regs hA1 t htt
                    rw [hn] at hx
                    exact ⟨hreq y (List.mem_reverse.1 hy) x hx, fun hg => hGr x hg y (List.mem_reverse.1 hy) hx⟩
                  have hfr := fill_rec (cal := List.range N) hA (cut_own_loc _ hcA) (cut_tries_loc hcA)
                    (cut_own_loc _ hcR) (cut_tries_loc hcR)
                    (cut_own_loc _ hcG) (cut_tries_loc hcG)
                    ((cut_own_loc _ hcAR).mono (fun x hx => hARr x hx))
                    ((wr_loc KB).mono (fun x ⟨q, hq, e⟩ => by rw [← e]; exact hKB q hq))
                    (fun x hx => (hAr x hx).2) (fun x hx hg => hGp Rr hRr x hg hx) ho hk
                    (fun q _ => (Nat.lt_or_ge q.1 N).imp List.mem_range.2 id)
                  exact ((fillTries_agree _ _ _ (fillOwn_C _ a)).trans hfr).trans
                    (wr_agree KB _ _ (fillTries_agree _ _ _ (fillOwn_C _ a').symm))
                case hPf =>
                  refine hP _ _ ?_ (fillTries_above _ _ ?_)
                  · refine fillOwn_keeps (D := fun y => y < N ∨ ∃ z ∈ R, y ∈ flattenNeed z.2.1)
                      (fun m y v hm hy => ?_) _ a' (fun y hy => ?_) hPa
                    · rcases hy with hy | hy
                      · exact hP _ _ hm (Above.put N m y _ hy)
                      · exact hPR m y v hm hy
                    · rcases List.mem_append.1 hy with hy | hy
                      · rcases List.mem_append.1 hy with hy | hy
                        · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hcA y hy
                          obtain ⟨z, hz, hn⟩ := takeRec_regs hA1 tk htk
                          rw [hn] at hr'
                          exact Or.inl (hreq z (List.mem_reverse.1 hz) _ hr')
                        · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hcAR y hy
                          obtain ⟨z, hz, hn⟩ := takeRec_regs hAR tk htk
                          rw [hn] at hr'
                          exact Or.inr ⟨z, List.mem_reverse.1 hz, hr'⟩
                      · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hcR y hy
                        exact Or.inl (hpend Rr hRr tk htk _ hr')
                  intro t htt r hr
                  rw [ht] at htt
                  rcases List.mem_append.1 htt with htt | htt
                  · rcases List.mem_append.1 htt with htt | htt
                    · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hcA t htt r hr
                      obtain ⟨y, hy, hn⟩ := takeRec_regs hA1 tk htk
                      rw [hn] at hr'
                      exact hreq y (List.mem_reverse.1 hy) r hr'
                    · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hcG t htt r hr
                      exact hGN r ⟨tk, htk, hr'⟩
                  · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hcR t htt r hr
                    exact hpend Rr hRr tk htk r hr'
  · intro st tr a a' hA hPa
    obtain ⟨AR, hAR, _, hcr⟩ := hR a' hPa
    simp only [softX, he, he']
    rw [softJump_eq, softJump_eq, hsb, takenAt_eq, hrec a a' hA, hp, hAR]
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases hRr : pend s' rq' o with
      | none => trivial
      | some Rr =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, cutAll_append]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcG : cutAll e.sur e.b.less G with
          | none =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => trivial
            | some _ => rw [hcAR] at hcr; exact hcr.elim
          | some cG =>
            rw [hcG] at hcr
            cases hcAR : cutAll e.sur e.b.less AR with
            | none => rw [hcAR] at hcr; exact hcr.elim
            | some cAR =>
              rw [hcAR] at hcr
              obtain ⟨ht, _, _⟩ := hcr
              cases hcR : cutAll e.sur e.b.less Rr with
              | none => trivial
              | some cR =>
                simp only [Option.map_some, Option.bind_some]
                rw [ht, List.append_assoc]
                exact jumpTom_rel hP O scry e hned hpro J hJ st tr a a' hA hPa _

/-! ## 2. The run, the hooks at the block of a bond respecting the stores up to ops -/

/-- `runSoft_prepB` with ops in front of the blocks of bonds (`B`): there the requests at the block do the same
on the two sides, and the hooks respect the stores up to the ops (`Hook.RespK`). -/
theorem runSoft_prepKB {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C B : Nat → Prop) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} {X X' : Hook σ} (K : Nat → List Pole) {rq rq' : List Req}
    (hbl : ∀ o, C o → HoonMap.get bl' o = (HoonMap.get bl o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hreg : ∀ o b, C o → HoonMap.get bl o = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ o, C o → ¬ B o → (HoonMap.get bl o).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree N a a' → P a' →
      EntryRel O scry N P (K o) st tr (fills a (rq.filter (·.o == o))) a' (rq'.filter (·.o == o)))
    (hXC : ∀ o, C o → ¬ B o → HookOK N P C K X X' o)
    (hEB : ∀ o, C o → B o → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P [] st tr (fills a (rq.filter (·.o == o))) a' (rq'.filter (·.o == o)))
    (hXB : ∀ o, C o → B o → Hook.RespK O scry N P (fun j => C j.there ∧ j.args = []) (K o) X X' o)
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
      by_cases hB : B j.there
      · refine ORel.mono (fun _ _ h => h) (fun j' hj' => ?_)
          (blockRestX_respK hP O scry (hXB _ hC.1 hB) b hrb.body hrb.fin _ _ st tr a a'
            (hEB _ hC.1 hB st tr a a' hA' (hP _ _ hR.2 hV')))
        rcases hj' with hj' | ⟨hj', ha⟩
        · exact ⟨hcl j' hj', fun r hr => hrb.fin r (jmpRegs_finRegs hj' r hr)⟩
        · exact ⟨hj', fun r hr => by rw [ha] at hr; cases hr⟩
      · refine ORel.mono (fun _ _ h => h) (fun j' hj' => ?_)
          (blockRestX_pre hP C O scry K j.there (hXC _ hC.1 hB) b hrb.body hrb.fin _ _ st tr a a'
            (hE _ hC.1 hB (by rw [hb]; rfl) st tr a a' hA' (hP _ _ hR.2 hV')))
        rcases hj' with hj' | ⟨hj', ha⟩
        · exact ⟨hcl j' hj', fun r hr => hrb.fin r (jmpRegs_finRegs hj' r hr)⟩
        · exact ⟨hj', fun r hr => by rw [ha] at hr; cases hr⟩

/-- `runSoft_tail_prepB` with ops in front of the blocks of bonds: from a block `t` without parameters that is
no block of a bond, the two sides on stores of their own that the entry at `t` relates. -/
theorem runSoft_tail_prepKB {N : Nat} {P : Regs → Prop} (hP : Stable N P) (C B : Nat → Prop) {O : Oracle σ}
    {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ}
    (K : Nat → List Pole) {rq rq' : List Req} (t : Nat) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → ¬ B x → (HoonMap.get bl x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree N a a' → P a' →
      EntryRel O scry N P (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (hXC : ∀ x, C x → ¬ B x → HookOK N P C K X X' x)
    (hEB : ∀ x, C x → B x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → P a' →
      EntryRel O scry N P [] st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (hXB : ∀ x, C x → B x → Hook.RespK O scry N P (fun j => C j.there ∧ j.args = []) (K x) X X' x)
    (st : σ) (m a1' : Regs) (tr : Trace)
    (hE2 : EntryRel O scry N P (K t) st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
    runSoft O bl X rq scry st m tr ⟨[], t⟩ = runSoft O bl' X' rq' scry st a1' tr ⟨[], t⟩ := by
  refine runSoft_step_rel (R := fun a a' => Agree N a a' ∧ P a') (J := fun j => j ∈ Opt.getJmps bt.fin)
    (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_
  · rw [stepX_inert (j := ⟨[], t⟩) hXt.1, stepX_inert (j := ⟨[], t⟩) hXt.2, blockStep_nopar O scry _ hpar,
      blockStep_nopar O scry ⟨bt.par, K t ++ bt.body, bt.fin⟩ hpar]
    exact blockRest_pre hP O scry bt (K t) hrt.body hrt.fin _ _ st tr m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runSoft_prepKB hP C B K hbl hreg hE hXC hEB hXB st1 a a' tr1 j1 (hsucc j1 hJ)
      (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 hR.2

/-! ## 3. `RunS` of the two states -/

/-- **The run of a state with ops `K` in front of its blocks, the blocks of bonds too, and other records of its
soft calls, from the store `m'`**, against the run of the state without them from the store of the world, from a
block `o` without parameters that is no block of a bond: the same, when at every block that is no block of a
bond the entry of the one side is the entry of the other with the ops (`EntryRel`), at the block of a bond the
requests at the block do the same and the hooks of the two states respect the stores up to the ops
(`Hook.RespK`), no soft call is opened, and the entry at `o` relates the two stores. -/
theorem RunS_prepK2 {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (m' : Regs) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.RespK w.O gul s.g.re P J (K x) (softX w.O gul s (L ++ w.frames))
        (softX w.O gul s' (L' ++ w.frames)) x)
    (hE : ∀ x, x ≠ o → HoonMap.get s.soft x = none → (HoonMap.get (unpM s.g) x).isSome = true →
      ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hEB : ∀ x e, HoonMap.get s.soft x = some e → ∀ (st : σ) (tr : Trace) (a a' : Regs),
      Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re P [] st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      m' ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) { w with store := m' } s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prepKB hP (fun x => x < s.g.bo ∧ rank x < rank o)
    (fun x => (HoonMap.get s.soft x).isSome = true) K o bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (hX o hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ ?_ ?_ w.st w.store m' w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx hB hbx st tr a a' hA hp
    have he : HoonMap.get s.soft x = none := by
      cases h : HoonMap.get s.soft x with
      | none => rfl
      | some e => rw [h] at hB; exact absurd rfl hB
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) he hbx st tr a a' hA hp
  · intro x hx hB
    have he : HoonMap.get s.soft x = none := by
      cases h : HoonMap.get s.soft x with
      | none => rfl
      | some e => rw [h] at hB; exact absurd rfl hB
    exact Or.inl ⟨softX_inert he, softX_inert (hX x he)⟩
  · intro x hx hB st tr a a' hA hp
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hB; cases hB
    | some e => exact hEB x e he st tr a a' hA hp
  · intro x hx hB
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hB; cases hB
    | some e =>
      exact hR x e he _ (fun hk => ⟨⟨hok.soft.out x e he hk, Nat.lt_trans (hrankS x e he hk) hx.2⟩, rfl⟩)

end Formalization.SkaModel.RunSpec
