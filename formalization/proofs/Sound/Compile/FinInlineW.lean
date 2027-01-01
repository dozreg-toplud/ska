import proofs.Sound.Compile.FinProgTop
import proofs.Sound.Analysis.AnnotSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (FIN) of an entry by arguments born at an INLINED nomm

The driver compiles an entry by arguments from the INLINED nomm `nm` of the bell (an annotation of the formula of
the bell at its sock, `hin`), not from the nomm `nmc` of the code table (`hcb`).  The law `FinAt`
reads `code b = some nm` at ONE place: the pessimized shape, where the code falls back to the
bell by subject on the rebuilt subject and the oracle is right there by `OracleAt.soft`, whose premise is the
reference on the TABLE nomm at a fuel below `fuel + 1`.

**What does not hold.**  `FinAt need code b nm str` at the inlined nomm does not follow: `inl_same`
(`proofs/Sound/Analysis/AnnotSame.lean`) ties the two nomms at SOME fuel, and the fuel of `nommF` is a depth.  A direct call
of the table nomm evaluates the nomm of the formula-formula at the depth of the callee's nomm (`nommStep`, case
`n2 p q (some _)`), an inlined call (`n7 p q`) does not evaluate it.  So the table nomm can need MORE fuel than
the inlined one (for example 3 against 2), and an oracle that is right only below `fuel + 1`
is not bound at the fall of the pessimized shape, at the least fuel of the inlined nomm.

**What holds, proved here.**  The same law against an oracle that is right AT EVERY FUEL (`FinAtW`; its consumer, the backward clause,
reads (FIN) at the escape oracle `escH`, which does not count fuel): `finAtW_of_naryI`.  The
pessimized chain of `FinOpen.lean`, `FinPre.lean`, `FinAdapt.lean` is repeated with the one line changed
(`fin_of_leaves_pes1W`); where the shape is not pessimized the law is `fin_of_cls`, which never read the table.
`FinAt.toW`: the old law gives the new one.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **(FIN) against an oracle that is right at every fuel**: the text of `FinAt` (`Fin.lean`) with
`∀ n, OracleAt O code need n 1` in the place of `OracleAt O code need fuel 1`. -/
def FinAtW (need : Bell → Option NeedOrd) (rets : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun) (fuel : Nat),
    (∀ n, OracleAt (gul := gul) O code need n 1) → OracleRetsAt O gul rets →
    Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    split str.need subj = some vals →
    blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur (nommF libT gul code fuel trace subj nm)

/-- The law by fuel gives the law at every fuel. -/
theorem FinAt.toW {need : Bell → Option NeedOrd} {rets : Bell → Option Rets} {code : Bell → Option Nomm} {b : Bell}
    {nm : Nomm} {str : Straight TM} (h : FinAt (gul := gul) need rets code b nm str) :
    FinAtW (gul := gul) need rets code b nm str :=
  fun O st trace subj vals fuel hO => h O st trace subj vals fuel (hO fuel)

theorem FinAtW.need_le {need need' : Bell → Option NeedOrd} {rets : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} {str : Straight TM} (h : FinAtW (gul := gul) need' rets code b nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinAtW (gul := gul) need rets code b nm str :=
  fun O st trace subj vals fuel hO => h O st trace subj vals fuel (fun n => (hO n).need_le hle)

/-- **The fall read off**: where the answer of a call is, up to the content of mean frames, a result `r` of the
reference whose product has the pairs of the shape `mine`, the answer through `fitRet mine` (the block of
`+soft-back` takes the product apart by `mine`) is `r` too. -/
theorem blur_fitRet_of {mine : Rets} {tr : Trace} {c : Option (Tone × σ)} {r : Tone}
    (h : blur (c.map (·.1)) = blur (some r)) (hp : ∀ v, r = Tone.zero v → (mine.parts v).isSome = true) :
    blur ((c.map (fitRet mine tr)).map (·.1)) = blur (some r) := by
  cases c with
  | none => exact h
  | some a =>
    obtain ⟨t, st⟩ := a
    cases t with
    | zero v =>
      have e : r = Tone.zero v := by
        cases r with
        | zero v' =>
          have h' : some (Tone.zero v) = some (Tone.zero v') := h
          cases h'; rfl
        | one b' =>
          have h' : some (Tone.zero v) = some (Tone.one b') := h
          cases h'
        | two t' =>
          have h' : some (Tone.zero v) = some (Tone.two _) := h
          cases h'
      cases hpv : mine.parts v with
      | none =>
        have h0 := hp v e
        rw [hpv] at h0
        cases h0
      | some vs =>
        show blur (some (fitRet mine tr (Tone.zero v, st)).1) = _
        rw [fitRet_some hpv]
        exact h
    | one b' =>
      show blur (some (fitRet mine tr (Tone.one b', st)).1) = _
      rw [fitRet_oneT]
      exact h
    | two t' =>
      show blur (some (fitRet mine tr (Tone.two t', st)).1) = _
      rw [fitRet_two]
      exact h

/-- **(FIN) at a pessimized shape**, from the same; (SOFT) is `soft_law`. -/
theorem fin_of_leaves_pes1W (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hCo : CoerceLaw1 (gul := gul) env.mine b.less S.s1 S.nex S.nedF S.s3)
    {nmc : Nomm} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAtW (gul := gul) env.need env.rets code b nm str := by
  have D := S.doneLeaves_of hc hen hsr hcl L
  intro σ O st trace subj vals fuel hO hR hF hB hs hsp
  have hfin := S.fin
  simp only [Option.map_some, finPes] at hfin
  cases hcs : coerceSoftM env.mine b (env.ring b) np S.bak.1 S.nex.th.there S.g4 with
  | none => rw [hcs] at hfin; cases hfin
  | some x =>
    obtain ⟨⟨nd, first⟩, g'⟩ := x
    rw [hcs] at hfin
    simp only [Option.bind_some] at hfin
    obtain ⟨hok4, _⟩ := S.ok4 D
    obtain ⟨_, ⟨b4, hb4, _⟩, h0, htgt0, hback, hnd, hlt, hnp⟩ := S.at4 D
    have ho : S.nex.th.there < S.g4.bo := (hok4.lab _ b4 hb4).1
    have ho0 : 0 < S.nex.th.there := by
      cases e : S.nex.th.there with
      | zero => rw [e] at hb4; rw [h0] at hb4; cases hb4
      | succ k => exact Nat.succ_pos k
    obtain ⟨hSoft, a1, a2, a3, a4⟩ :=
      soft_law hok4 (bakeGo_noLax _ _ _ _ S.bake) hnd hlt hnp ho ho0 htgt0 hback hcs
    obtain ⟨hneed, hrunS⟩ := straight_law_of hfin a1 a2 a3 a4
    have hsp' := hsp
    rw [hneed] at hsp'
    obtain ⟨m', hm'⟩ := fill_of_split whole nd subj vals HoonMap.empty hsp'
    rw [hrunS O st trace gul subj vals m' hsp' hm']
    have hS := hSoft O st trace gul subj m' hB hm'
    cases hfb : fillNeed whole S.bak.1 subj HoonMap.empty with
    | some mB =>
      rw [hfb] at hS
      rw [hS]
      exact fin_tail1 (gul := gul) env snd code b nm hc hen hsr hcl S hCo (bake_law S D) O st trace subj fuel mB
        ((hO fuel).weaken (Nat.le_refl _) (by omega)) hR hF hB hs (fun v hv => hrm subj hB fuel trace v hv) hfb
    | none =>
      rw [hfb] at hS
      obtain ⟨x, hx, hrun⟩ := hS
      rw [hrun]
      cases hr : nommF libT gul code fuel trace subj nm with
      | none => rw [hr] at hs; cases hs
      | some r =>
        obtain ⟨m, hm⟩ := (inl_same libT gul hc hcb hin hB trace r).mpr ⟨fuel, hr⟩
        exact blur_fitRet_of ((hO m).soft st b nmc str.need subj x trace r m (by omega) hcb hnb hB (hneed ▸ hx) hm).1
          (fun v e => hrm subj hB fuel trace v (by subst e; exact hr))

/-- **(FIN) at a pessimized shape**, with the closing at s3 put in. -/
theorem fin_of_sim_pesW (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hok3 : StOK S.s3)
    (hD : DoneAt env.mine env.need S.s3 S.nex.th.there)
    {nmc : Nomm} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAtW (gul := gul) env.need env.rets code b nm str :=
  fin_of_leaves_pes1W (gul := gul) env snd code b nm hc hen hsr hcl S L (coerceLaw1_of_sim hSim hok3 hD) hcb hin hnb hrm

/-- **(FIN) at a pessimized shape, without D6.** -/
theorem fin_of_pre_pesW (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (hP : PreR env.mine env.need S.s3 P) (hT : TriesAll S.s3)
    (hS : ∀ x e, HoonMap.get S.s3.soft x = some e →
      StartOK ⟨S.s3.g, S.s3.soft, HoonMap.empty⟩ x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.s3.g.bo)
    {nmc : Nomm} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAtW (gul := gul) env.need env.rets code b nm str :=
  have hD := doneAt_of_preR hP hT hS hlab
  fin_of_sim_pesW env snd code b nm hc hen hsr hcl S ⟨L, S.d6_of_doneAt hD⟩ hSim hP.ok hD hcb hin hnb hrm

/-- **(FIN) at a pessimized shape, from the entry invariant of the walk.** -/
theorem fin_of_walk_pesW (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop}
    (hPre : WalkIn env.mine env.need ({ S.s1 with g := S.g2 } : GenSf TM) P S.nedF S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hS : ∀ x e, HoonMap.get S.s1.soft x = some e →
      StartOK ({ S.s1 with g := S.g2 } : GenSf TM) x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.g2.bo)
    {nmc : Nomm} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAtW (gul := gul) env.need env.rets code b nm str :=
  (walk_s3 S hPre hT hS hlab).elim fun P' h' =>
    fin_of_pre_pesW (gul := gul) env snd code b nm hc hen hsr hcl S L hSim h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 hcb hin hnb hrm

/-- **(FIN) at a pessimized shape, from the state behind `+run`.** -/
theorem fin_of_s1_pesW (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.mine env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    {nmc : Nomm} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAtW (gul := gul) env.need env.rets code b nm str :=
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  fin_of_walk_pesW env snd code b nm hc hen hsr hcl S L hSim hw.1 hT hw.2.1 hw.2.2 hcb hin hnb hrm

/-- **(FIN) at a pessimized shape, from `Cls`**, the same discharged. -/
theorem fin_of_cls_pesW (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str)
    (hcn : capeNorm S.cape = true)
    {nmc : Nomm} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAtW (gul := gul) env.need env.rets code b nm str :=
  have h := S.sim_T_of hc hen hsr hcl hcn
  fin_of_s1_pesW env snd code b nm hc hen hsr hcl S (S.runLeaves_of hc hen hsr hcl) h.1
    (s1Pre_of (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl) (S.reqN_of hc hen hsr hcl)
      (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
      (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)) h.2 hcb hin hnb hrm

/-- **(FIN) at every fuel of an entry by arguments that is the model's compile of an INLINED nomm**: `nmc` is the
nomm of the code table, `nm` the nomm of the birth ((INLINE): `hin`).  Where the shape is not pessimized the law
by fuel holds (`fin_of_cls`); where it is, the fall to the bell by subject is read at the table nomm through
`inl_same`, at the fuel at which the table nomm returns. -/
theorem finAtW_of_naryI {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm nmc : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm) (h : NaryOK (gul := gul) need rts code b nm str) :
    FinAtW (gul := gul) need rts code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen, hsr, hcl, hm, hstr, hOw, hrl, hra⟩ := h
  subst hstr
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  -- the shape of the member at the inlined nomm: a product of `nm` is a product of the nomm of the table
  have hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true :=
    fun subj hB fuel trace v hv =>
      (inl_same libT gul hc hcb hin hB trace (Tone.zero v)).mpr ⟨fuel, hv⟩ |>.elim
        fun m hm' => hra nmc hcb subj hB m trace v hm'
  cases pes with
  | none =>
    have h1 : FinAtW (gul := gul) env.need env.rets code b nm out.str :=
      FinAt.toW (gul := gul) (fin_of_cls env snd code b nm hc hen hsr hcl S hcn hrm)
    have h2 : FinAtW (gul := gul) need env.rets code b nm out.str := FinAtW.need_le (gul := gul) h1 hle
    intro σ O st trace subj vals fuel hO hR
    exact h2 O st trace subj vals fuel hO (hR.rets_le hrl)
  | some np =>
    have h1 : FinAtW (gul := gul) env.need env.rets code b nm out.str :=
      fin_of_cls_pesW env snd code b nm hc hen hsr hcl S hcn hcb hin (hnb rfl) hrm
    have h2 : FinAtW (gul := gul) need env.rets code b nm out.str := FinAtW.need_le (gul := gul) h1 hle
    intro σ O st trace subj vals fuel hO hR
    exact h2 O st trace subj vals fuel hO (hR.rets_le hrl)

end Formalization.SkaModel.RunSpec
