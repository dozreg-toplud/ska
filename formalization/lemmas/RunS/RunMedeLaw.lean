import lemmas.RunS.RunMedeWalk
import lemmas.RunS.RunNamesMede
import lemmas.RunS.RunSixLaw
import lemmas.RunS.RunFrontVMede

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for `[%1 k]` toward a need with entries at soft labels: the law (M4; track RN1, Fable 5.2, 2026-12-16)

`+mede` (Hoon line 5967) toward `[%next laz then]` in a state with open soft calls, where entries of `laz` may be
at soft labels.  The new block `[~ ~ %hop then]`, then the walk of the gate over the sure part and the entries
(`walkM` of `RunMedeWalk.lean`).  The run of the new code from the new block is the run of the old code from
`then` with the requests of the need about the constant:

* at a block that is no block of a bond the ops in front do what the requests there do (`WkM.sem`) and leave the
  immediates of `+crash-need` in their new registers (`WkM.imm`);
* the block of the bond of a call is entered from the head of the call only ((DOM), `SoftDom.pred`), so on entry
  those registers hold their atoms, and the hook at the block cuts the records as the old hook cuts the requests
  at the labels of the call, up to the immediates in front of the block (`softX_respKR` from `WkM.cut`).

1. `pend_regsB`, `EntryRel.imm`, `runSoft_hop_tail`.
2. `mede_nextS`: `PostN` and `RunEqNA`, from (PIECE) of the need.  (DOM) is `StOK.dom` of the old state (a field
   of `StOK` since the fold, proved at every step of the compiler), and of the new one in `PostN.ok`.
3. `one_next_P`, `law_oneP`: the law of `[%1 k]` in the class of the round, with no premise.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. Helpers -/

/-! ### The texts (K), (M) of the mono `&` `cel` across the walk of `+mede` (run 46, 2026-12-23) -/

/-- The walk of `+mede` keeps the keys of `soft.gen`. -/
theorem WkM.softNone {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R)
    (hs : ∀ t, HoonMap.get s'.soft t = Option.none) : ∀ t, HoonMap.get s.soft t = Option.none := by
  intro t
  have := w.soft t
  rw [hs t] at this
  cases h0 : HoonMap.get s.soft t with
  | none => rfl
  | some e => rw [h0] at this; cases this

/-- **(K) across the walk of `+mede`**, with the frame of the ops (`FrontCel`, track W: `medeWalkS_front`). -/
theorem WkM.celKeep {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R)
    (hf : FrontCel s.g s'.g) : CelKeep s s' :=
  CelKeep.prep (K := K) (fun o => w.prep.blocks o) (hf.opsCel w.prep rfl)

/-- **(PAR-KEEP) across the walk of `+mede`.** -/
theorem WkM.parKeep {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) : ParKeep s s' :=
  ParKeep.prep (K := K) (fun o => w.prep.blocks o)

/-- **(M) across the walk of `+mede`** from a state with no soft call open, when the block of every request is
guarded: with no soft call there is no soft label (`StOK.sofp`), so a block that holds no request is untouched. -/
theorem WkM.monoC {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) (hok : StOK s)
    (hs : ∀ t, HoonMap.get s.soft t = Option.none) (h : MonoC s) (hf : FrontCel s.g s'.g)
    (hL : ∀ q ∈ L, CelLab s q.o) : MonoC s' := by
  refine h.prep (K := K) (fun o b r hb hr hn => ?_) (fun o => w.prep.blocks o) fun o b hb => ?_
  · rw [w.cond]
    exact hn
  · by_cases hx : ∃ q ∈ L, q.o = o
    · obtain ⟨q, hqL, hqo⟩ := hx
      have hc := hL q hqL
      rw [hqo] at hc
      exact Or.inr ⟨hf.opsCel w.prep rfl o (by rw [hb]; rfl), hc b hb⟩
    · refine Or.inl (w.nil o fun q hq => ⟨fun e => hx ⟨q, hq, e⟩, fun p hp => ?_⟩)
      have := hok.sofp q.o p hp
      rw [hs p.o] at this
      cases this

/-- A noun among those of the requests at the labels of the call `o` is that of a request at a label of `o`. -/
theorem pend_regsB {s : GenSf TM} {rq : List Req} {o : Nat} {ts : List Taken} (h : pend s rq o = some ts) :
    ∀ t ∈ ts, ∃ q ∈ rq, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ t.ned = q.sur.ned := by
  intro t ht
  unfold pend at h
  obtain ⟨q, hq, hf⟩ := mapM_mem h t ht
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  unfold takePend at hf
  unfold atBond at hq2
  cases hp : HoonMap.get s.sofp q.o with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rw [hp] at hf hq2
    simp only [Option.bind_some] at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact ⟨q, hq1, p, hp, by simpa using hq2, rfl⟩
    · cases hf

/-- The entry of a block whose ops leave immediates in their registers. -/
theorem EntryRel.imm {O : Oracle σ} {scry : Noun} {N : Nat} {K : List Pole} {st : σ} {tr : Trace}
    {x : Option Regs} {m' : Regs} {rqs' : List Req} {H : List (Nat × Noun)}
    (h : EntryRel O scry N (fun _ => True) K st tr x m' rqs') (hi : ImmAt K H) :
    EntryRel O scry N (fun m => ∀ q ∈ H, read q.1 m = some q.2) K st tr x m' rqs' := by
  cases x with
  | none => exact h
  | some m2 =>
    obtain ⟨m2', m3', h1, h2, hA, _⟩ := h
    exact ⟨m2', m3', h1, h2, hA, hi O scry st m2' tr _ m3' tr st h2⟩

/-- Immediates in registers from `N` up stay through writes below `N`. -/
theorem stable_imm {N : Nat} {L : List (Nat × Noun)} (hL : ∀ q ∈ L, N ≤ q.1) :
    Stable N (fun m => ∀ q ∈ L, read q.1 m = some q.2) := by
  intro a a' hP hAb q hq
  have := hP q hq
  unfold read at this ⊢
  rw [hAb q.1 (hL q hq)]
  exact this

/-- **A new block that hops to `t`, then the block `t`, then the rest**: as `runSoft_hop_prep`, with the rest of
the two runs given from stores that agree below `N` and meet `P` after the ops in front of `t`. -/
theorem runSoft_hop_tail {N : Nat} {P : Regs → Prop} (hP : Stable N P) {O : Oracle σ} {scry : Noun}
    {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req} (o t : Nat) (Ko Kt : List Pole) (bt : Blob)
    (ho : HoonMap.get bl' o = some ⟨[], Ko, Termin.hop ⟨[], t⟩⟩) (hXo : X'.Inert o)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, Kt ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hXt : X.Inert t ∧ X'.Inert t)
    (hrest : ∀ (st1 : σ) (a a' : Regs) (tr1 : Trace) (j1 : Jmp), Agree N a a' → P a' → j1 ∈ Opt.getJmps bt.fin →
      runSoft O bl X rq scry st1 a tr1 j1 = runSoft O bl' X' rq' scry st1 a' tr1 j1)
    (st : σ) (m : Regs) (tr : Trace) (Y : Option Regs)
    (hT1 : EntryRel O scry N (fun _ => True) Ko st tr Y m (rq'.filter (·.o == o)))
    (hT2 : match Y with
      | none => fills m (rq.filter (·.o == t)) = none
      | some a1 => ∀ a1', Agree N a1 a1' →
          EntryRel O scry N P Kt st tr (fills m (rq.filter (·.o == t))) a1' (rq'.filter (·.o == t))) :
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
  have hRcrash : fills m (rq.filter (·.o == t)) = none →
      runSoft O bl X rq scry st m tr ⟨[], t⟩ = some (Tone.two tr, st) := by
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
    refine (runSoft_step_rel (R := fun a a' => Agree N a a' ∧ P a') (J := fun j => j ∈ Opt.getJmps bt.fin)
      (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_).symm
    · rw [stepX_inert (j := ⟨[], t⟩) hXt.1, stepX_inert (j := ⟨[], t⟩) hXt.2, blockStep_nopar O scry _ hpar,
        blockStep_nopar O scry ⟨bt.par, Kt ++ bt.body, bt.fin⟩ hpar]
      exact blockRest_pre hP O scry bt Kt hrt.body hrt.fin _ _ st tr m m1 (hT2 m1 hA)
    · intro st1 a a' tr1 j1 hR hJ
      exact hrest st1 a a' tr1 j1 hR.1 hR.2 hJ

/-! ## 2. The case -/

/-- The immediates that the walk put in front of the block `x` are in their registers. -/
def HoldsAt (H : Nat → List (Nat × Noun)) (x : Nat) (m : Regs) : Prop := ∀ q ∈ H x, read q.1 m = some q.2

/-- The immediates in front of the head of the soft call whose bond is at `x` are in their registers. -/
def HoldsB (s : GenSf TM) (H : Nat → List (Nat × Noun)) (x : Nat) (m : Regs) : Prop :=
  ∀ e, HoonMap.get s.soft x = some e → ∀ q ∈ H e.head, read q.1 m = some q.2

set_option maxHeartbeats 1600000 in
/-- **(RUN) for `[%1 k]` toward `[%next laz th]`, entries at soft labels included: the law of `+mede`** (M4).
From (PIECE) of the need (`SoftPiece`) and (TAG) (`KeysOK`: no two entries at one place): what the call hands
back (`PostN`) and (RUN) (`RunEqNA`).  (DOM) of the state is `hok.dom`. -/
theorem mede_nextS (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (k : Noun) (laz : Lazy LS)
    (th : Jmp) (sa sb : GenSf TM) (o : Nat) (hm : medeLS th k laz sa = some (o, sb))
    (hok : StOK sa) (hG : GoalN sa laz th) (hpc : SoftPiece sa laz)
    (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ sa q) (hkeys : KeysOK laz)
    (region : List Nat) (hnormA : NormA laz) (hnormB : NormB laz) :
    PostN sa sb laz th region ⟨ofSure Sure.bunt, jmp0 o⟩ ∧
      RunEqNA ans gul env code sup (Nomm.n1 k) laz th sa sb ⟨ofSure Sure.bunt, jmp0 o⟩ ∧ RecK sa sb := by
  have hdom : SoftDom sa := hok.dom
  cases th with
  | mk targs tt =>
  have hta : targs = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have htlt : tt < sa.g.bo := htl.1
  have hts : HoonMap.get sa.soft tt = none := hG.th_soft
  have hok1 : StOK (hopS sa ⟨[], tt⟩) := StOK_emit hok _
    (by intro t ht; simp [finTargets] at ht; subst ht; exact htlt)
    (by simp [Opt.blockDefs]) (by simp [Opt.finRegs, Opt.jmpRegs])
    (by intro t ht; simp [finTargets] at ht; subst ht; exact hts)
  -- `+mede`: the new block, then the walk
  have hm' : walkLazyS (medeGateS k) sa.g.bo laz (hopS sa ⟨[], tt⟩) = some ((), sb) ∧ o = sa.g.bo := by
    unfold medeLS at hm
    obtain ⟨o', s1, he, hm⟩ := bind_some hm
    rw [emit_eq sa _ hok.nodrop] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    have hm2 : (if (hopS sa ⟨[], tt⟩).g.drop = true then (pure sa.g.bo : CMS TM Nat) else
        (walkLazyS (medeGateS k) sa.g.bo laz >>= fun _ => pure sa.g.bo)) (hopS sa ⟨[], tt⟩) = some (o, sb) := hm
    rw [if_neg (by rw [hok1.nodrop]; simp)] at hm2
    obtain ⟨u, s2, hw, hp⟩ := bind_some hm2
    have hp' : some (sa.g.bo, s2) = some (o, sb) := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hm'
  have hregs : regsOf (about k sa.g.bo laz whole) = lazyRegs laz := regsOf_about k _ laz whole
  have hbo_p : HoonMap.get sa.sofp sa.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hbo_s : HoonMap.get sa.soft sa.g.bo = none := hok.soft_none (Nat.le_refl _)
  have htno : HoonMap.get sa.sofp tt = none := hok.not_label (by rw [hbt]; rfl)
  -- the places of the entries of the need are old
  have hlt_o : ∀ q ∈ entries (A 0) laz whole, q.o < sa.g.bo := fun q hq => EntAt.lt hok (hG.ent q hq)
  have hlt_k : ∀ q ∈ entries k laz whole, q.o < sa.g.bo := by
    intro q hq
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    rw [← ho]; exact hlt_o q' hq'
  have habout : ∀ q ∈ about k sa.g.bo laz whole,
      q.o = sa.g.bo ∨ ∃ q' ∈ entries (A 0) laz whole, q'.o = q.o ∧ q'.sur = q.sur := by
    intro q hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (entries_o hq)
  -- no entry of the need is at the block of a bond
  have hnb : ∀ q ∈ entries (A 0) laz whole, HoonMap.get sa.soft q.o = none := by
    intro q hq
    rcases hG.ent q hq with ⟨_, h⟩ | h
    · exact h
    · cases hp : HoonMap.get sa.sofp q.o with
      | none => rw [hp] at h; cases h
      | some p =>
        cases hs : HoonMap.get sa.soft q.o with
        | none => rfl
        | some e =>
          have h1 := (hok.soft.lab q.o p hp).2
          have h2 := hok.soft.key q.o e hs
          rw [h1] at h2; cases h2
  -- the walk
  have hwp : WalkPre sa.g.re (hopS sa ⟨[], tt⟩).g (about k sa.g.bo laz whole) :=
    ⟨hok1.nodrop, Nat.le_refl _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hEM : ∀ q ∈ about k sa.g.bo laz whole, EntM (hopS sa ⟨[], tt⟩) q := by
    intro q hq
    rcases habout q hq with e | ⟨q', hq', ho, hs⟩
    · exact Or.inl ⟨by rw [e]; exact hbo_p, by rw [e]; exact hbo_s⟩
    · rcases hG.ent q' hq' with ⟨hb, hs0⟩ | hl
      · exact Or.inl ⟨by rw [← ho]; exact hok.not_label hb, by rw [← ho]; exact hs0⟩
      · cases hp : HoonMap.get sa.sofp q'.o with
        | none => rw [hp] at hl; cases hl
        | some sp =>
          have hc := hok.sofp _ sp hp
          cases hc' : HoonMap.get sa.soft sp.o with
          | none => rw [hc'] at hc; cases hc
          | some c =>
            obtain ⟨d1, d2⟩ := hdom.lab _ sp c hp hc'
            exact Or.inr ⟨sp, c, by rw [← ho]; exact hp, hc', d1, d2,
              by rw [← hs]; exact (hpc q' hq' sp hp c hc').1⟩
  have hnd : ((about k sa.g.bo laz whole).map (·.o)).Nodup := by
    rw [about_eq, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      have := hlt_k q hq
      have e' : q.o = sa.g.bo := e
      omega
    · have e : (entries k laz whole).map (·.o) = (entries (A 0) laz whole).map (·.o) := by
        simp [entries, List.map_map]
      rw [e]; exact hkeys
  have hplA : ∀ q ∈ about k sa.g.bo laz whole, ∀ o' c, HoonMap.get (hopS sa ⟨[], tt⟩).soft o' = some c →
      c.plain ≠ q.o ∧ c.last ≠ q.o := by
    intro q hq o' c hc
    have hc' : HoonMap.get sa.soft o' = some c := hc
    rcases habout q hq with e | ⟨q', hq'', ho, _⟩
    · have := hok.plain_lt hc'
      have := hok.last_lt hc'
      omega
    · rw [← ho]
      exact ⟨fun e' => (hG.own.ent q' hq'' o' c hc').2.1 e'.symm, fun e' => (hG.own.ent q' hq'' o' c hc').1 e'.symm⟩
  obtain ⟨K0, H, KB, R, wk⟩ := walkM (N := sa.g.re) k sa.g.bo laz _ sb hw hok1 hwp hEM hnd hplA
  have hre : sa.g.re ≤ sb.g.re := wk.re_le
  have hgb_bo : sb.g.bo = sa.g.bo + 1 := wk.bo
  -- (G), (K), run 46: the requests of the walk are at the new block and at the entries of the goal
  have hLc : ∀ q ∈ about k sa.g.bo laz whole, CelLab (hopS sa ⟨[], tt⟩) q.o :=
    celLab_about (fun q hq => (hG.cel.entC q hq).emitS_old (EntAt.lt hok (hG.ent q hq)) _) k
      (CelLab.emitS_new sa opsCel_nil) whole
  have hKw : CelKeep (hopS sa ⟨[], tt⟩) sb := wk.celKeep (medeWalkS_front hw)
  have hsoft : ∀ x, HoonMap.get sb.soft x =
      (HoonMap.get sa.soft x).map fun e => { e with req := R x ++ e.req } := wk.soft
  have hRK : RecK sa sb := fun x c' hc' => by
    rw [hsoft x] at hc'
    cases hc0 : HoonMap.get sa.soft x with
    | none => rw [hc0] at hc'; cases hc'
    | some c => rw [hc0] at hc'; cases hc'; exact ⟨c, rfl, rfl, rfl, rfl⟩
  have hsofp : ∀ l, HoonMap.get sb.sofp l =
      if l ∈ (about k sa.g.bo laz whole).map (·.o) then none else HoonMap.get sa.sofp l := wk.sofp
  have hHge : ∀ x, ∀ q ∈ H x, sa.g.re ≤ q.1 := fun x q hq => (wk.hreg x q hq).1
  -- the open code of the new state
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy sa.g.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM sb.g) x =
      (HoonMap.get (unpM (hopS sa ⟨[], tt⟩).g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact wk.unpM x
  have hunp1 : ∀ x, HoonMap.get (unpM (hopS sa ⟨[], tt⟩).g) x =
      if x = sa.g.bo then some ⟨[], [], Termin.hop ⟨[], tt⟩⟩ else HoonMap.get (unpM sa.g) x := by
    intro x
    show HoonMap.get (unpM (emitS sa ⟨[], [], Termin.hop ⟨[], tt⟩⟩).g) x = _
    rw [get_unpM_emitS]
    rfl
  have hget_new : HoonMap.get (unpM sb.g) sa.g.bo = some ⟨[], K sa.g.bo, Termin.hop ⟨[], tt⟩⟩ := by
    rw [hunp, hunp1, if_pos rfl]; simp
  have hget_old : ∀ x, x ≠ sa.g.bo → HoonMap.get (unpM sb.g) x =
      (HoonMap.get (unpM sa.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x hx; rw [hunp, hunp1, if_neg hx]
  have fA : ∀ x, x ≠ sa.g.bo →
      (about k sa.g.bo laz whole).filter (·.o == x) = (entries k laz whole).filter (·.o == x) := by
    intro x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  have fAo : (about k sa.g.bo laz whole).filter (·.o == sa.g.bo) = [⟨sa.g.bo, laz.sure, k, whole⟩] := by
    rw [about_eq, filter_cons_eq (⟨sa.g.bo, laz.sure, k, whole⟩ : Req),
      filter_o_nil (fun q hq => Nat.ne_of_lt (hlt_k q hq))]
  have hnoK : ∀ x, x < sa.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → ¬ SoftBlk sa laz x → K x = [] := by
    intro x hx hq hsb
    have hU : Untouched (hopS sa ⟨[], tt⟩) (about k sa.g.bo laz whole) x := by
      intro q hq'
      rcases habout q hq' with e | ⟨q', hq'', ho, _⟩
      · refine ⟨by omega, fun p hp => ?_⟩
        have hp' : HoonMap.get sa.sofp q.o = some p := hp
        rw [e, hbo_p] at hp'; cases hp'
      · refine ⟨by rw [← ho]; exact hq q' hq'', fun p hp => ?_⟩
        have hp' : HoonMap.get sa.sofp q'.o = some p := by rw [ho]; exact hp
        exact ⟨fun e => hsb ⟨q', hq'', p, hp', Or.inl e⟩, fun c hc e => hsb ⟨q', hq'', p, hp', Or.inr ⟨c, hc, e⟩⟩⟩
    rw [hKdef, wk.nil x hU]
    rfl
  -- the view (track W, run six, 2026-12-24): the hop block keeps the side (`VwN.hopKeep`), then the consumer of
  -- the soft gate (`VwG.ofFrontM` on `medeWalkS_fw`; the source of a new record by `WkM.rsrc`, `hreg`, `once`,
  -- `rh`)
  have hvw : Total.VwN sa sb laz ⟨[], tt⟩ ⟨ofSure Sure.bunt, jmp0 sa.g.bo⟩ := by
    have hElt : ∀ e ∈ laz.ents, e.o < sa.g.bo := fun e he =>
      hlt_o ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
    have h1 : Total.VwN sa (hopS sa ⟨[], tt⟩) laz ⟨[], tt⟩ ⟨laz, jmp0 sa.g.bo⟩ :=
      Total.VwN.hopKeep (s1 := sa) (s0 := sa) rfl rfl rfl rfl rfl hok hG.th_args htlt hElt rfl (fun _ h => h)
    obtain ⟨B, hB, fw⟩ := medeWalkS_fw k sa.g.bo laz _ sb hw hok1 hwp hEM hnd hplA hbo_p
    have eK : ∀ x b K', HoonMap.get (hopS sa ⟨[], tt⟩).g.blocks x = some b →
        HoonMap.get sb.g.blocks x = some ⟨b.par, K' ++ b.body, b.fin⟩ → K' = K0 x := by
      intro x b K' hb hb'
      have h1 := wk.prep.blocks x
      rw [hb] at h1
      have h1' : HoonMap.get sb.g.blocks x = some ⟨b.par, K0 x ++ b.body, b.fin⟩ := h1
      exact Total.front_inj hb' h1'
    have eR : ∀ c e R', HoonMap.get (hopS sa ⟨[], tt⟩).soft c = some e →
        HoonMap.get sb.soft c = some { e with req := R' ++ e.req } → R' = R c :=
      fun c e R' hc hc' => Total.recs_inj hc' (by rw [wk.soft, hc]; rfl)
    have hG2 : Total.VwG (hopS sa ⟨[], tt⟩) sb laz.ents sa.g.bo (flattenNeed laz.sure.ned) [] sa.g.bo [] := by
      refine Total.VwG.ofFrontM B fw hok1 (fun l => ?_) hbo_s (fun k0 b hb => ?_)
        (fun c e R' y hc hc' hy => ?_)
      · -- a soft label keeps its part, or is retired and is the label of an entry
        rw [wk.sofp l]
        by_cases hl : l ∈ (about k sa.g.bo laz whole).map (·.o)
        · rw [if_pos hl]
          obtain ⟨q, hq, e⟩ := List.mem_map.1 hl
          rcases habout q hq with e0 | ⟨q', hq', ho, _⟩
          · refine Or.inl ?_
            have e1 : l = sa.g.bo := by rw [← e]; exact e0
            rw [e1]; exact hbo_p.symm
          · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq'
            exact Or.inr ⟨rfl, e', he', by rw [← e]; exact ho⟩
        · rw [if_neg hl]; exact Or.inl rfl
      · -- nothing jumps to the new block
        have hb' : HoonMap.get (HoonMap.put sa.g.blocks sa.g.bo ⟨[], [], Termin.hop ⟨[], tt⟩⟩) k0 = some b := hb
        rw [HoonMap.get_put] at hb'
        by_cases hk : k0 = sa.g.bo
        · rw [if_pos hk] at hb'
          cases hb'
          intro hm
          simp [finTargets] at hm
          omega
        · rw [if_neg hk] at hb'
          intro hm
          have := (hok.lab k0 b hb').2 _ hm
          omega
      · -- the source of a new record
        have hyR : y ∈ R c := by rw [← eR c e R' hc hc']; exact hy
        obtain ⟨q, hq, eq⟩ := wk.rsrc c e hc y hyR
        have hge : (hopS sa ⟨[], tt⟩).g.re ≤ y.1 := by rw [← eq]; exact (wk.hreg e.head q hq).1
        refine ⟨hge, by rw [wk.cond]; exact cond_none_of_ge hok1 hge, fun x b K' hb hb' hd => ?_,
          fun c2 e2 R2 y2 hc2 hc2' hy2 hm => ?_⟩
        · obtain ⟨R'', hR'', hsrc, _⟩ := fw.fv.req c e hc
          have eR'' : R'' = R c := eR c e R'' hc hR''
          rcases hsrc y (by rw [eR'']; exact hyR) with h0 | ⟨bh, Kh, hbh, hbh', hdh⟩
          · exact h0.elim
          · rw [eK x b K' hb hb'] at hd
            rw [eK e.head bh Kh hbh hbh'] at hdh
            exact wk.once.2 x e.head y.1 (by rw [hb]; rfl) (by rw [hbh]; rfl) hd hdh
        · have hy2R : y2 ∈ R c2 := by rw [← eR c2 e2 R2 hc2 hc2']; exact hy2
          exact (wk.rh c2 y2 hy2R y.1 hm).2 e.head q hq eq.symm
    have h2 : Total.VwN (hopS sa ⟨[], tt⟩) sb laz (jmp0 sa.g.bo) ⟨ofSure Sure.bunt, jmp0 sa.g.bo⟩ :=
      Total.VwN.ofFront (sr0 := Sure.bunt) hG2
    exact Total.VwN.then (s1' := hopS sa ⟨[], tt⟩) (nq := ⟨laz, jmp0 sa.g.bo⟩) h1 h2 rfl rfl rfl rfl
      (Nat.le_succ _) (Nat.le_refl _) (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun _ _ h => h) (fun _ h => Or.inr h)
  have hpost : PostN sa sb laz ⟨[], tt⟩ region ⟨ofSure Sure.bunt, jmp0 sa.g.bo⟩ := by
    refine ⟨⟨⟨wk.ok hok1 (wk.noPl hok1 hplA), by omega, hre, ?frame, fun x _ h => wk.soft_none h, ?sold, ?spold,
      fun x _ => wk.cond x, ?keep, ?front, rfl, Or.inl (Nat.le_refl _), ⟨_, hget_new, rfl⟩, ?ent, EntReg.ofSure _ _ _,
      wk.soft_none hbo_s, ?regs, ?nodup,
      ?ncond, ?cond, ?tags, ?enttag, (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl,
      ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
      (by have h := wk.reqOld; rw [regsOf_about] at h; exact h.base (Nat.le_succ _) (Nat.le_refl _) rfl),
      (fun h _ => absurd h (by show ¬ sa.g.bo < sa.g.bo; omega)),
      (Defs.emit hok (R := fun x => x ∈ lazyRegs laz) ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (by simp [Opt.blockDefs])).trans
        (by have h := wk.defs; rw [regsOf_about] at h; exact h) (Nat.le_refl _) (fun _ _ h => h),
      Once.bunt _, OwnP.ofAll hok (OwnAll.trans (OwnAll.sameF (s := sa) (s' := hopS sa ⟨[], tt⟩) rfl (BFr.emit hok _)) (wk.ownAll (fun q hq p hp => by
          have hp' : HoonMap.get sa.sofp q.o = some p := hp
          rcases habout q hq with e | ⟨q', hq'', ho, hs⟩
          · rw [e, hbo_p] at hp'; cases hp'
          · have := hsh q' hq'' p (by rw [ho]; exact hp')
            rw [hs] at this
            exact this) hok1 (by rw [hregs]; exact hG.nodup)
          (fun x hx => by
            rw [hregs] at hx
            exact (hG.once.emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (by simp [Opt.blockDefs])) x hx)
          (normT_about hnormA hnormB))) (fun _ => rfl)
        (fun q hq => by cases hq), fun _ _ _ _ => hvw⟩,
      (fun t ht hn hj => wk.noJmp (hj.emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (by simp [finTargets]; exact hn))),
      fun hj => wk.noJmp (hj.emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (fun hm => by
        have e : sa.g.bo = tt := List.mem_singleton.1 hm
        omega)),
      fun _ => (EJ.emit hok ⟨[], [], Termin.hop ⟨[], tt⟩⟩
        (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)).trans (wk.ej hok1 (fun _ => False))
        (Nat.le_succ _) (fun _ hf => hf.elim),
      fun hs => BornP.keys (s := sa) hs (fun x h => wk.soft_none h) _,
      fun hs => ChainN.ofKeys (s := sa) hs (fun x h => wk.soft_none h), fun hS => (hS.emitHop hok.toLab [] rfl htlt (par_nil_of_unp hG.th_blk) hG.cel.thC).prepB wk.prep rfl (wk.blkCel hok1 (hS.emitHop hok.toLab [] rfl htlt (par_nil_of_unp hG.th_blk) hG.cel.thC).cel (medeWalkS_front hw))
        (fun hs => wk.monoC hok1 (wk.softNone hs)
          ((hS.emitHop hok.toLab [] rfl htlt (par_nil_of_unp hG.th_blk) hG.cel.thC).monoC (wk.softNone hs))
          (medeWalkS_front hw) hLc)
        (RawOnceB.ofWalk (hS.emitHop hok.toLab [] rfl htlt (par_nil_of_unp hG.th_blk) hG.cel.thC).once hok1 wk.prep rfl
          (fun x p hp d hd => (wk.dfs x p hp d hd).2) wk.once (defFresh_about_emit hG.defFresh _ _ whole _)),
      (CelKeep.emitS sa _).trans hKw (Nat.le_succ _),
      (ParKeep.emitS sa _).trans wk.parKeep (Nat.le_succ _),
      CelG.ofSure _ (hKw sa.g.bo (Nat.lt_succ_self _) (CelLab.emitS_new sa opsCel_nil))⟩, ?fam, ?names⟩
    case names =>
      -- the pass of (NAMES): the hop block names no register; the walk is `medeS_names`
      exact (Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) ⟨[], [], Termin.hop ⟨[], tt⟩⟩
        (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs] at hx)).trans
        (medeS_names k sa.g.bo laz _ sb hw hok1 hwp hEM hnd hplA
          ⟨Nat.lt_succ_self _, hbo_p,
            Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _))⟩
          ((hG.needFam hok hkeys).mono (Nat.le_refl _) rfl (Nat.le_succ _) rfl rfl))
        (Nat.le_refl _) (Nat.le_succ _) (fun _ _ h => h)
        (fun ep hep h => h.elim (fun e => absurd e (by omega)) id)
    case fam =>
      -- the pass of (HOME): the hop block names no register; the walk is `medeS_fam`
      rintro ⟨hH, hGF, hPF⟩
      obtain ⟨h1, f1, _⟩ := hH.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _)
        ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs] at hx)
      have g1 : FamG (hopS sa ⟨[], tt⟩) laz := FamG.fly f1 h1 ⟨hGF, hPF⟩ hG.regs (fun _ _ => rfl)
      obtain ⟨h2, f2⟩ := medeS_fam k sa.g.bo laz _ sb hw hok1 hwp hEM hnd hplA
        ⟨Nat.lt_succ_self _, hbo_p,
          Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _))⟩
        ((hG.needFam hok hkeys).mono (Nat.le_refl _) rfl (Nat.le_succ _) rfl rfl) g1
      exact ⟨FamG.ofSureFree h2 (fun x hx => by cases hx), f1.trans f2 (Nat.le_refl _)⟩
    case sold =>
      intro x hx hq
      have hr := (wk.rnil x (fun q hq' p hp => by
        rcases habout q hq' with e | ⟨q', hq'', ho, _⟩
        · have hp' : HoonMap.get sa.sofp q.o = some p := hp
          rw [e, hbo_p] at hp'; cases hp'
        · exact hq q' hq'' p (by rw [ho]; exact hp))).1
      rw [hsoft, hr]
      cases HoonMap.get sa.soft x <;> rfl
    case spold =>
      intro l hl hq
      have hnm : l ∉ (about k sa.g.bo laz whole).map (·.o) := by
        intro hm
        obtain ⟨q, hq', e⟩ := List.mem_map.1 hm
        have e0 : q.o = l := e
        rcases habout q hq' with e' | ⟨q', hq'', ho, _⟩
        · omega
        · exact hq q' hq'' (ho.trans e0)
      rw [hsofp, if_neg hnm]
    case tags =>
      intro o _
      show HoonMap.get sb.g.tags o = _
      rw [wk.tags]; rfl
    case enttag => intro q hq; cases hq
    case cond =>
      intro x e h
      rw [wk.cond] at h
      exact Or.inl h
    case frame =>
      intro x hx _ hq hsb
      rw [hget_old x (Nat.ne_of_lt hx), hnoK x hx hq hsb]
      cases HoonMap.get (unpM sa.g) x <;> rfl
    case keep =>
      intro x b hb
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨⟨b.par, K x ++ b.body, b.fin⟩, ?_, rfl⟩
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case front =>
      intro x b _ hb _
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨K x, ?_⟩
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case ent => intro q hq; cases hq
    case regs => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
    case nodup => show (lazyRegs (ofSure (Sure.bunt : Sure LS))).Nodup; rw [lazyRegs_bunt]; exact List.nodup_nil
    case ncond => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
  refine ⟨hpost, ?_, hRK⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA _ _ _ hS
  refine ⟨whole, ?_⟩
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
    show RunSpec.blur (RunS (gul := gul) w sb ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
        | some (Tone.zero v) => RunSpec.KS (gul := gul) w sa (CGoalL.next laz ⟨[], tt⟩) v whole rs
        | x => x)
    have href : nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) = some (Tone.zero k) := rfl
    rw [href]
    show RunSpec.blur (RunS (gul := gul) w sb ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (RunS (gul := gul) w sa ⟨[], tt⟩ (about k tt laz whole ++ riders tt rs))
    rw [RunS_eq, RunS_eq]
    obtain ⟨Q, hQ⟩ : ∃ Q : List Req, Q = (about k tt laz whole ++ riders tt rs) ++ w.frames := ⟨_, rfl⟩
    obtain ⟨Q', hQ'⟩ : ∃ Q' : List Req,
      Q' = (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames := ⟨_, rfl⟩
    have hW' : WOld w sa (rs.map (·.1)) := ⟨hW.store, fun q hq => ⟨(hW.frames q hq).1, fun r hr =>
      ⟨((hW.frames q hq).2 r hr).1, fun l hl => ((hW.frames q hq).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
    obtain ⟨hRl, hRA'⟩ := List.pairwise_cons.1 hRA
    -- the registers of the need, and those of the riders and the other frames
    have inLaz : ∀ q ∈ entries k laz whole, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs laz := by
      intro q hq x hx
      obtain ⟨q', hq', _, hs⟩ := entries_o hq
      exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)
    have outS : ∀ t, ∀ e ∈ ridersS t rs, ∀ x ∈ flattenNeed e.sur.ned, x ∉ lazyRegs laz := by
      intro t e he x hx hl
      simp only [ridersS, List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact hRl r hr x hl (mem_lazyRegs.2 (Or.inl hx))
    have outE : ∀ e ∈ ridersE rs, ∀ x ∈ flattenNeed e.sur.ned, x ∉ lazyRegs laz := by
      intro e he x hx hl
      simp only [ridersE, List.mem_flatMap] at he
      obtain ⟨r, hr, he⟩ := he
      obtain ⟨q', hq', _, hs⟩ := entries_o he
      exact hRl r hr x hl (mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩))
    have outF : ∀ e ∈ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x ∉ lazyRegs laz := fun e he x hx =>
      ((hW.frames e he).2 x hx).2 laz (by simp)
    have hrdr : ∀ t, ∀ q ∈ riders t rs, ∀ r ∈ flattenNeed q.sur.ned, r < sa.g.re ∧ r ∉ lazyRegs laz := by
      intro t q hq r hr
      simp only [riders, List.mem_flatMap] at hq
      obtain ⟨rd, hrd, hq⟩ := hq
      have hin : r ∈ lazyRegs rd.1 := by
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact mem_lazyRegs.2 (Or.inl hr)
        · obtain ⟨q', hq', _, hs⟩ := entries_o hq
          exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hr⟩)
      exact ⟨(hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r hin, fun hl => hRl rd hrd r hl hin⟩
    have hQ'r : ∀ q ∈ Q', ∀ r ∈ flattenNeed q.sur.ned, r < sa.g.re ∧ r ∉ lazyRegs laz := by
      intro q hq r hr
      rw [hQ'] at hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · rw [about_eq, entries_ofSure, List.mem_singleton] at hq
          subst hq
          have : r ∈ lazyRegs (ofSure (Sure.bunt : Sure LS)) := mem_lazyRegs.2 (Or.inl hr)
          rw [lazyRegs_bunt] at this; cases this
        · exact hrdr _ q hq r hr
      · exact ⟨((hW.frames q hq).2 r hr).1, outF q hq r hr⟩
    -- the requests at each block
    have fq'o : Q'.filter (·.o == sa.g.bo) = ⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs := by
      rw [hQ']; exact new_block_reqs hok w subj f rs hW' hN
    have fq'x : ∀ x, x ≠ sa.g.bo →
        Q'.filter (·.o == x) = (ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
      intro x hx
      rw [hQ', about_eq, entries_ofSure, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx),
        List.nil_append, List.filter_append, riders_at_other _ _ rs hx]
    have fqx : ∀ x, x ≠ tt → Q.filter (·.o == x) =
        (entries k laz whole).filter (·.o == x) ++ ((ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
      intro x hx
      rw [hQ, about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
        List.filter_append, riders_at_other _ _ rs hx, List.append_assoc]
    have fqt : Q.filter (·.o == tt) =
        ⟨tt, laz.sure, k, whole⟩ :: ((entries k laz whole).filter (·.o == tt) ++
          ((riders tt rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt))) := by
      rw [hQ, about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨tt, laz.sure, k, whole⟩ : Req),
        List.filter_append, List.filter_append, List.append_assoc]
    have hsemK : ∀ x, HoonMap.get sa.soft x = none → HoonMap.get sa.sofp x = none →
        OpsSem sa.g.re (fun _ => True) (K x) ((about k sa.g.bo laz whole).filter (·.o == x)) := by
      intro x h1 h2; rw [hKdef]; exact wk.sem x h1 h2
    have hImm : ∀ x, HoonMap.get sa.soft x = none → ImmAt (K x) (H x) := by
      intro x h1; rw [hKdef]; exact wk.imm x h1
    have hs_o : OpsSem sa.g.re (fun _ => True) (K sa.g.bo) [⟨sa.g.bo, laz.sure, k, whole⟩] := by
      rw [← fAo]; exact hsemK sa.g.bo hbo_s hbo_p
    have hs_x : ∀ x, x ≠ sa.g.bo → HoonMap.get sa.soft x = none → HoonMap.get sa.sofp x = none →
        OpsSem sa.g.re (fun _ => True) (K x) ((entries k laz whole).filter (·.o == x)) := by
      intro x hx h1 h2
      rw [← fA x hx]; exact hsemK x h1 h2
    have httbo : tt ≠ sa.g.bo := Nat.ne_of_lt htlt
    -- the key equation at the target
    have hkey : fills w.store (Q.filter (·.o == tt)) =
        (fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++ [⟨sa.g.bo, laz.sure, k, whole⟩])).bind
          (fun a1 => fills a1 (((ridersE rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt)) ++
            (entries k laz whole).filter (·.o == tt))) := by
      rw [fqt]
      refine fills_mede_key w.store _ _ _ _ (ridersS tt rs) _ _ _ _ (fun m => fillReq_bunt m _ _ _) (fun _ => rfl)
        (fills_ridersS sa.g.bo tt rs) (fun m => fills_riders_at tt rs m hRA') ?_ ?_
      · intro q hq e he r hr hr'
        simp only [List.mem_singleton] at he
        subst he
        exact outS _ q hq r hr (mem_lazyRegs.2 (Or.inl hr'))
      · intro q hq e he r hr hr'
        have hin := inLaz e (List.mem_filter.1 he).1 r hr'
        rcases List.mem_append.1 hq with hq | hq
        · exact outS _ q hq r hr hin
        · rcases List.mem_append.1 hq with hq | hq
          · exact outE q (List.mem_filter.1 hq).1 r hr hin
          · exact outF q (List.mem_filter.1 hq).1 r hr hin
    refine congrArg (fun (z : Option (Tone × σ)) => RunSpec.blur (z.map (·.1))) ?_
    rw [← hQ, ← hQ']
    have hsuccT : ∀ j ∈ Opt.getJmps bt.fin, j.there < sa.g.bo ∧ rank j.there < rank tt := by
      intro j hj
      exact htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    have hreg : ∀ x b, (x < sa.g.bo ∧ rank x < rank tt) → HoonMap.get (unpM sa.g) x = some b →
        RegsBelow sa.g.re b ∧ ∀ j ∈ Opt.getJmps b.fin, j.there < sa.g.bo ∧ rank j.there < rank tt := by
      intro x b hx hb
      refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
      have := (unpM_targets hok rank hrank hb).2 j.there (by
        rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
    have hnB : ∀ x, ¬ (HoonMap.get sa.soft x).isSome = true → HoonMap.get sa.soft x = none := by
      intro x h
      cases hs : HoonMap.get sa.soft x with
      | none => rfl
      | some e => rw [hs] at h; exact absurd rfl h
    have hPout : ∀ x, Stable sa.g.re (HoldsAt H x) := fun x => stable_imm (hHge x)
    have hPB : ∀ x, Stable sa.g.re (HoldsB sa H x) := fun x a a' hP hAb e he =>
      stable_imm (hHge e.head) a a' (hP e he) hAb
    have hE : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → ¬ (HoonMap.get sa.soft x).isSome = true →
        (HoonMap.get (unpM sa.g) x).isSome = true → ∀ (st : σ) (tr : Trace) (a a' : Regs),
        Agree sa.g.re a a' →
        EntryRel w.O gul sa.g.re (HoldsAt H x) (K x) st tr (fills a (Q.filter (·.o == x))) a'
          (Q'.filter (·.o == x)) := by
      intro x hx hxB hxb st tr a a' hA
      have hxs := hnB x hxB
      have hxo : x ≠ sa.g.bo := Nat.ne_of_lt hx.1
      have hxt : x ≠ tt := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
      rw [fqx x hxt, fq'x x hxo]
      refine EntryRel.imm (entryRel_of_sem (hs_x x hxo hxs (hok.not_label hxb)) w.O gul st tr _ _ _ a a'
        (FRel.fills _ hA) (fun _ _ => trivial) (fills_swap _ _ a ?_)) (hImm x hxs)
      intro q hq e he r hr hr'
      have hin := inLaz q (List.mem_filter.1 hq).1 r hr
      rcases List.mem_append.1 he with he | he
      · exact outE e (List.mem_filter.1 he).1 r hr' hin
      · exact outF e (List.mem_filter.1 he).1 r hr' hin
    have hEB : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → (HoonMap.get sa.soft x).isSome = true →
        ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree sa.g.re a a' → HoldsB sa H x a' →
        EntryRel w.O gul sa.g.re (HoldsB sa H x) [] st tr (fills a (Q.filter (·.o == x))) a'
          (Q'.filter (·.o == x)) := by
      intro x hx hxB st tr a a' hA hP
      have hxo : x ≠ sa.g.bo := Nat.ne_of_lt hx.1
      have hxt : x ≠ tt := fun e => by rw [e, hts] at hxB; cases hxB
      have hfe : Q.filter (·.o == x) = Q'.filter (·.o == x) := by
        rw [fqx x hxt, fq'x x hxo, filter_o_nil (fun q hq e => ?_), List.nil_append]
        obtain ⟨q', hq', ho, _⟩ := entries_o hq
        rw [← e, ← ho, hnb q' hq'] at hxB; cases hxB
      rw [hfe]
      refine entryRel_of_sem (OpsSem.nil _ _) w.O gul st tr _ _ _ a a' (FRel.fills _ hA) (fun y hy => ?_)
        (by rw [List.append_nil])
      refine hPB x a' y hP (fun z hz => fills_get _ a' y hy z (fun q hq hzq => ?_))
      have := (hQ'r q (List.mem_filter.1 hq).1 z hzq).1
      omega
    have hsame : ∀ q : Req, (q.o = sa.g.bo ∨ q ∈ ridersE rs ++ w.frames) →
        HoonMap.get sb.sofp q.o = HoonMap.get sa.sofp q.o := by
      intro q hq
      rw [hsofp]
      split
      · rename_i hm
        obtain ⟨q1, hq1, e⟩ := List.mem_map.1 hm
        have e0 : q1.o = q.o := e
        rcases habout q1 hq1 with e' | ⟨q', hq', ho, _⟩
        · rw [← e0, e', hbo_p]
        · cases hp : HoonMap.get sa.sofp q.o with
          | none => rfl
          | some p =>
            rcases hq with hq | hq
            · rw [hq, hbo_p] at hp; cases hp
            · exact absurd (ho.trans e0).symm (hLA q' hq' (by rw [ho, e0, hp]; rfl) q hq)
      · rfl
    have hsb_o : HoonMap.get sb.sofp sa.g.bo = none := by
      rw [hsame ⟨sa.g.bo, Sure.bunt, subj, f⟩ (Or.inl rfl)]; exact hbo_p
    have hXB : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → (HoonMap.get sa.soft x).isSome = true →
        Hook.RespK w.O gul sa.g.re (HoldsB sa H x)
          (fun j => (j.there < sa.g.bo ∧ rank j.there < rank tt) ∧ j.args = [] ∧
            ¬ (HoonMap.get sa.soft j.there).isSome = true) (K x)
          (softX w.O gul sa Q) (softX w.O gul sb Q') x := by
      intro x hx hxB
      cases he : HoonMap.get sa.soft x with
      | none => rw [he] at hxB; cases hxB
      | some e =>
        obtain ⟨G, hG0, hkb, hcut⟩ := wk.cut x e he
        have hKx : K x = immOps (KB x) := by rw [hKdef]; exact wk.bond x e he
        rw [hKx]
        have hGa : pend sa (about k tt laz whole) x = some G := by
          rw [about_eq, pend_cons_none (q := ⟨tt, laz.sure, k, whole⟩) htno]
          rw [about_eq, pend_cons_none (s := hopS sa ⟨[], tt⟩) (q := ⟨sa.g.bo, laz.sure, k, whole⟩) hbo_p] at hG0
          exact hG0
        have hGlaz : ∀ y, TReg G y → y ∈ lazyRegs laz := by
          intro y hy
          obtain ⟨q, hq, hr⟩ := treg_pend hG0 hy
          rw [← hregs]
          exact List.mem_flatMap.2 ⟨q, hq, hr⟩
        have hGpiece : ∀ y, TReg G y → ∀ z ∈ e.req, y ∉ flattenNeed z.2.1 := by
          rintro y ⟨t, ht, hy⟩
          obtain ⟨q, hq, p, hp, hpo, hn⟩ := pend_regsB hG0 t ht
          rw [hn] at hy
          have hp0 : HoonMap.get sa.sofp q.o = some p := hp
          rcases habout q hq with e' | ⟨q', hq', ho, hs⟩
          · rw [e', hbo_p] at hp0; cases hp0
          · have hp' : HoonMap.get sa.sofp q'.o = some p := by rw [ho]; exact hp0
            have he' : HoonMap.get sa.soft p.o = some e := by rw [hpo]; exact he
            obtain ⟨_, b⟩ := hpc q' hq' p hp' e he'
            exact fun z hz => b z hz y (by rw [hs]; exact hy)
        have hpend_eq : pend sa Q x = (pend sb Q' x).map fun L => G ++ L := by
          have e1 : pend sa Q x = (pend sa (riders tt rs ++ w.frames) x).map fun L => G ++ L := by
            rw [hQ, List.append_assoc, pend_append, hGa]; rfl
          have e2 : pend sb Q' x = pend sa (riders tt rs ++ w.frames) x := by
            rw [hQ', List.append_assoc]
            show pend sb (⟨sa.g.bo, Sure.bunt, subj, f⟩ :: (riders sa.g.bo rs ++ w.frames)) x = _
            rw [pend_cons_none (q := ⟨sa.g.bo, Sure.bunt, subj, f⟩) hsb_o,
              pend_congr (s' := sb) (s := sa) (fun q hq => hsame q (by
                rcases List.mem_append.1 hq with h | h
                · rcases riders_mem h with h | h
                  · exact Or.inl h
                  · exact Or.inr (List.mem_append.2 (Or.inl h))
                · exact Or.inr (List.mem_append.2 (Or.inr h))))]
            exact pend_of_labs (by rw [labs_append, labs_append, labs_riders hbo_p rs, labs_riders htno rs]) x
          rw [e1, e2]
        refine softX_respKR (hPB x) w.O gul he (by rw [hsoft, he]; rfl) (fun y _ => by rw [wk.unp]; rfl)
          hpend_eq (fun y hy => unproxy_lt hok (hok.soft.req x e he y hy).1)
          (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk)
          (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) ?hpend
          (fun y hy => by
            obtain ⟨q, hq, hr⟩ := treg_pend hG0 hy
            exact hwp.lt y (List.mem_flatMap.2 ⟨q, hq, hr⟩)) ?hR
          (fun q hq => (hkb q hq).imp id (fun h => h.1)) ?hPK ?hPR (fun y hy z hz => hGpiece y hy z hz) ?hGp
          _ ?hJ
        case hpend =>
          intro ts hts t ht r hr
          obtain ⟨q, hq, hn⟩ := pend_regs hts t ht
          rw [hn] at hr
          exact (hQ'r q (List.mem_filter.1 hq).1 r hr).1
        case hR =>
          intro a' hPa
          obtain ⟨AR, h1, h2, h3⟩ := hcut a' (hPa e he)
          exact ⟨AR, by rw [wk.unp]; exact h1, fun y hy => (h2 y hy).imp id (fun h => h.1), h3⟩
        case hPR =>
          intro m y v hP hy e' he' q hq
          obtain ⟨z, hz, hy⟩ := hy
          have := hP e' he' q hq
          unfold read at this ⊢
          rw [HoonMap.get_put, if_neg (fun e0 => (wk.rh x z hz y hy).2 e'.head q hq e0.symm)]
          exact this
        case hPK =>
          intro m hP e' he' q hq
          have := hP e' he' q hq
          unfold read at this ⊢
          rw [(wr_loc (KB x)).out m q.1 (fun ⟨y, hy, e⟩ => wk.kbh x e'.head y hy q hq e)]
          exact this
        case hGp =>
          rintro ts hts y hy ⟨t, ht, hyt⟩
          obtain ⟨q, hq, hn⟩ := pend_regs hts t ht
          rw [hn] at hyt
          exact (hQ'r q (List.mem_filter.1 hq).1 y hyt).2 (hGlaz y hy)
        case hJ =>
          intro hk
          refine ⟨⟨hok.soft.out x e he hk, Nat.lt_trans (hrankS x e he hk) hx.2⟩, rfl, fun h => ?_⟩
          have h' : (HoonMap.get sa.soft e.out).isSome = true := h
          rw [hdom.out x e he hk] at h'; cases h'
    have heads : ∀ (st1 : σ) (a a' : Regs) (tr1 : Trace) (j1 : Jmp), Agree sa.g.re a a' → HoldsAt H tt a' →
        j1 ∈ Opt.getJmps bt.fin →
        runSoft w.O (unpM sa.g) (softX w.O gul sa Q) Q gul st1 a tr1 j1 =
          runSoft w.O (unpM sb.g) (softX w.O gul sb Q') Q' gul st1 a' tr1 j1 := by
      intro st1 a a' tr1 j1 hA hP hJ
      refine runSoft_heads (N := sa.g.re) (fun x => x < sa.g.bo ∧ rank x < rank tt)
        (fun x => (HoonMap.get sa.soft x).isSome = true) K (HoldsB sa H) (HoldsAt H) hPB hPout
        (fun x hx => hget_old x (Nat.ne_of_lt hx.1)) hreg ?hsucc hE ?hX hXB hEB ?hBs st1 a a' tr1 j1
        (hsuccT j1 hJ) (fun r hr => (unpM_regs hok hbt).fin r (jmpRegs_finRegs hJ r hr)) hA ?hPj
      case hsucc =>
        intro x b _ _ hb j hj _ m hPm e he
        obtain ⟨h1, _⟩ := hdom.predU x b hb j hj e he
        rw [h1]; exact hPm
      case hX =>
        intro x _ hxB
        exact ⟨softX_inert (hnB x hxB), softX_inert (wk.soft_none (hnB x hxB))⟩
      case hBs =>
        intro x b _ hxB hb j hj hjB
        cases hc : HoonMap.get sa.soft j.there with
        | none => rw [hc] at hjB; cases hjB
        | some c =>
          have := (hdom.predU x b hb j hj c hc).2
          rw [this] at hxB; cases hxB
      case hPj =>
        intro _ e he
        obtain ⟨h1, _⟩ := hdom.predU tt bt hbt j1 hJ e he
        rw [h1]; exact hP
    have hT1 : EntryRel w.O gul sa.g.re (fun _ => True) (K sa.g.bo) w.st w.trace
        (fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++ [⟨sa.g.bo, laz.sure, k, whole⟩]))
        w.store (Q'.filter (·.o == sa.g.bo)) := by
      rw [fq'o]
      exact entryRel_of_sem hs_o w.O gul w.st w.trace _ _ _ w.store w.store (FRel.fills _ (Agree.refl _ _))
        (fun _ _ => trivial) rfl
    have app := runSoft_hop_tail (N := sa.g.re) (hPout tt) (O := w.O) (scry := gul) (bl := unpM sa.g)
      (bl' := unpM sb.g) (X := softX w.O gul sa Q) (X' := softX w.O gul sb Q') (rq := Q) (rq' := Q')
      sa.g.bo tt (K sa.g.bo) (K tt) bt hget_new (softX_inert (wk.soft_none hbo_s)) hbt hpar
      (by rw [hget_old tt httbo, hbt]; rfl) (unpM_regs hok hbt)
      ⟨softX_inert hts, softX_inert (wk.soft_none hts)⟩ heads w.st w.store w.trace
    cases hX : fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++
        [⟨sa.g.bo, laz.sure, k, whole⟩]) with
    | none =>
      rw [hX] at hT1
      refine app none hT1 ?_
      show fills w.store (Q.filter (·.o == tt)) = none
      rw [hkey, hX]; rfl
    | some a1 =>
      rw [hX] at hT1
      refine app (some a1) hT1 ?_
      show ∀ a1', Agree sa.g.re a1 a1' →
        EntryRel w.O gul sa.g.re (HoldsAt H tt) (K tt) w.st w.trace
          (fills w.store (Q.filter (·.o == tt))) a1' (Q'.filter (·.o == tt))
      intro a1' hA
      rw [fq'x tt httbo, hkey, hX]
      exact EntryRel.imm (entryRel_of_sem (hs_x tt httbo hts htno) w.O gul w.st w.trace _ _ _ a1 a1'
        (FRel.fills _ hA) (fun _ _ => trivial) rfl) (hImm tt hts)

/-- **M4: (RUN) for `[%1 k]` toward a goal with a need in the class of the round** ((PIECE), and the record of
each call against `env`), `mono` `|`, whatever soft calls are open. -/
theorem one_next_P (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) :
    RunLawNGA ans gul (Ents (PieceE env.need)) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k) := by
  intro laz th region sa sb nex h hd hok hG hE hpre
  simp only [runLCS2] at h
  obtain ⟨o, s2, h1, h2⟩ := bind_some h
  have h2' : some ((⟨ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s2) = some (nex, sb) := h2
  cases h2'
  obtain ⟨hA, hB, hK⟩ := mede_nextS (gul := gul) env code sup k laz th sa sb o h1 hok hG hE.piece
    (fun q hq => (EntClass.piece env.need).sh _ _ (hE q hq)) (hpre.keys laz (by simp [goalNeeds])) region
    (hpre.norm laz (by simp [goalNeeds])) (hpre.normB laz (by simp [goalNeeds]))
  exact ⟨PreOK.envIf _ _ hK hd, hA, hB, Ents.ofSure _ _ _⟩

/-- **M4: the law of `[%1 k]`, `mono` `|`, in the class of the round** (`PieceE env.need`), with no premise,
whatever soft calls are open. -/
theorem law_oneP (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (k : Noun) :
    LawA ans gul (Ents (PieceE env.need)) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k) :=
  ⟨run_one_flat env snd code sup k (Ents.ofSure _), one_next_P env snd code sup k⟩

/-- **M4 in every class of entries that has (PIECE) and the record against `env`** (thirty-third run,
2026-12-21): `one_next_P` reads the class only through `PieceE`, and hands back a need with no entry. -/
theorem one_next_E (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) {E : GenSf TM → Req → Prop} (hEP : ∀ s q, E s q → PieceE env.need s q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k) := by
  intro laz th region sa sb nex h hd hok hG hE hpre
  simp only [runLCS2] at h
  obtain ⟨o, s2, h1, h2⟩ := bind_some h
  have h2' : some ((⟨ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s2) = some (nex, sb) := h2
  cases h2'
  have hE' : Ents (PieceE env.need) sa laz := fun q hq => hEP _ _ (hE q hq)
  obtain ⟨hA, hB, hK⟩ := mede_nextS (gul := gul) env code sup k laz th sa sb o h1 hok hG hE'.piece
    (fun q hq => (EntClass.piece env.need).sh _ _ (hE' q hq)) (hpre.keys laz (by simp [goalNeeds])) region
    (hpre.norm laz (by simp [goalNeeds])) (hpre.normB laz (by simp [goalNeeds]))
  exact ⟨PreOK.envIf _ _ hK hd, hA, hB, Ents.ofSure _ _ _⟩

/-- The law of `[%1 k]`, `mono` `|`, in every class of entries that has (PIECE) and the record against `env`. -/
theorem law_oneE (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (k : Noun) {E : GenSf TM → Req → Prop} (hEP : ∀ s q, E s q → PieceE env.need s q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k) :=
  ⟨run_one_flat env snd code sup k (Ents.ofSure _), one_next_E env snd code sup k hEP⟩

end Formalization.SkaModel.RunSpec
