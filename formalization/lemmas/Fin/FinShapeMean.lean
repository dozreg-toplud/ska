import lemmas.Fin.FinShapeBirth

/-!
# The walk at a `%mean` (track FIN, run thirteen)

The second place where the entry of a soft call is born.  The two walks go in the SAME order here: `+past-if` of the
goal, the block of the epilogue, the body `q`, `+bound`, the block of the prologue, then, unless meeting the need
of the trap's subject cannot crash (`+sound`), the birth (`+soft-new` at the prologue and `+soft-bond` on the side
of `+run`; `+id`, `(~(put in sofs) j)`, `+laze-ent-ne` on the side of `+run-shape`), then the subject `p` and
`+copy`.

* `bond_step`: `+soft-bond` as a step of the walk (the invariant, the ownership with the new label in front);
* `walk_mean`: the case `%mean`, under the equations of the environments that it reads (`pure`, `need`), `+sound`
  as the run side takes it, and `hpcE`: a normal need of the table is a piece (no `%lax`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- **`+soft-bond` as a step of the walk**: the invariant stays (the entry of `soft.gen` moves below `bo-gen`),
the new label `n` names the middle block `o` whole and is owned once, in front of the needs held. -/
theorem bond_step {ρ : Rens} {rs : Comp.RSt LS} {sC sD : GenSf TM} {cb : Nat} {subNed : Need} {region : List Nat}
    {nexArg : NextL LS} {K : List (LazyEnt LS)}
    (hI : StI ρ rs sC) (hO : Own sC.sofp K) (hK : ∀ k ∈ K, k.o < sC.g.bo) (hcb : cb < sC.g.bo)
    (e : softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region sC = some (nexArg, sD)) :
    ∃ n o h, nexArg = ⟨⟨Sure.bunt, [⟨n, [], ⟨subNed, HoonSet.empty⟩⟩]⟩, jmp0 h⟩ ∧ StI ρ rs sD ∧
      Own sD.sofp ([(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] ++ K) ∧
      sC.g.bo ≤ n ∧ n < sD.g.bo ∧ sC.g.bo ≤ sD.g.bo ∧ ThOK sD h ∧
      (∀ k ∈ K, HoonMap.get sD.sofp k.o = HoonMap.get sC.sofp k.o) ∧
      HoonMap.get sD.sofp n = some ⟨o, 1, 1⟩ ∧
      sureEmpty (⟨subNed, HoonSet.empty⟩ : Sure LS) = false := by
  obtain ⟨c, l0, o, h, n, rfl, ho, hh, hn, hc, bD, spD, soD, rfl, hse⟩ := softBond_inv e
  have bD' : sD.g.bo = sC.g.bo + 4 := bD
  refine ⟨n, o, h, rfl, ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_, hse⟩
  · refine hI.withTop (fun lb q hq => ?_) (by omega) (fun x hx => ?_)
    · rw [spD, HoonMap.get_put] at hq
      show lb < sD.g.bo
      by_cases e : lb = n
      · omega
      · rw [if_neg e] at hq
        have := hI.lab lb q hq
        omega
    · have hx' : sD.g.bo ≤ x := hx
      rw [soD, HoonMap.get_put, if_neg (by omega), HoonMap.get_del]
      rw [if_neg (by show ¬ x = cb; omega)]
      exact hI.top x (by omega)
  · rw [spD]
    exact own_cons_fresh (e := ⟨n, [], ⟨subNed, HoonSet.empty⟩⟩) hO (fun k hk => by
      have := hK k hk
      show k.o ≠ n
      omega)
  · exact ⟨by omega, by
      rw [spD, HoonMap.get_put, if_neg (by omega)]
      exact labOK_none hI.lab _ (by omega)⟩
  · intro k hk
    have := hK k hk
    rw [spD, HoonMap.get_put, if_neg (by omega)]
  · rw [spD, HoonMap.get_put, if_pos rfl]

set_option maxHeartbeats 6400000 in
/-- **The case `%mean`.**  The environments agree on what the case reads: the flag `pure` (`+mean-konst`) and
the need of the bell; `+sound` on the run side is `+sound`; a normal need of the table is a piece. -/
theorem walk_mean {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun}
    (hsn : ∀ nom ned b, soundS senv nom ned = some b → snd nom ned = b)
    (hpuE : ∀ b pu, senv.pure b = some pu → env.pure b = pu)
    (hndE : ∀ b, env.need b = senv.need b)
    (hpcE : ∀ b n, senv.need b = some n → NormO n → Pc n)
    (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.mean p b q body k) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hs' : Total.MeanOK senv b k ∧ Total.SndS senv p ∧ Total.SndS senv q ∧ Total.ShOK senv p ∧
      Total.ShOK senv q := hs
  obtain ⟨⟨⟨pu, hpuS⟩, hneedM, hless⟩, hsp, hsq, hsP, hsQ⟩ := hs'
  have hP := hp sup hsP hsup
  have hQ := hq sup hsQ hsup
  have hpuR : env.pure b = pu := hpuE b pu hpuS
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  -- the constant and the need, as both sides take them
  obtain ⟨ned, kon, hkS, hnS, hpcN, fe, fp, hrunC⟩ : ∃ (ned : NeedOrd) (kon : Bool),
      Comp.meanKonstS senv b k = some kon ∧
      (∀ r : Comp.RSt LS, (if kon = true then pure NeedOrd.none else shLiftS (senv.need b) : SM LS NeedOrd) r =
        some (ned, r)) ∧
      Pc ned ∧ ∃ fe fp : Need → Pole,
      (do
        let subNed ← liftS (needOrdAllocRegs ned)
        let nex ← liftS (simpleNextL gL)
        let nex ← liftS (pastIfL snd nex q region)
        let epil ← liftS (emit ⟨[], [fe subNed], Termin.hop nex.th⟩)
        let nexFol1 ← runLCS2 env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
        let nexFol2 ← liftS (lazyBound nexFol1 region)
        let prol ← liftS (emit ⟨[], [fp subNed], Termin.hop nexFol2.th⟩)
        let nexArg ← (if snd p ned then pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ else do
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          softBond ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ region : CMS TM (NextL LS))
        let nexTrap ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap nexFol2.laz : CMS TM (NextL LS)) st = some (nex, st') := by
    have noK : Comp.meanKonstS senv b k = some false → meanKonst env b k = Option.none →
        ∃ (ned : NeedOrd) (kon : Bool), Comp.meanKonstS senv b k = some kon ∧
          (∀ r : Comp.RSt LS, (if kon = true then pure NeedOrd.none else shLiftS (senv.need b) : SM LS NeedOrd) r =
            some (ned, r)) ∧ Pc ned ∧ env.need b = some ned ∧ kon = false := by
      intro hkS hkR
      obtain ⟨nB, hnB, hnormB⟩ := hneedM hkS
      refine ⟨nB, false, hkS, fun r => ?_, hpcE b nB hnB hnormB, by rw [hndE]; exact hnB, rfl⟩
      rw [if_neg Bool.false_ne_true]
      show shLiftS (senv.need b) r = _
      rw [hnB]
      rfl
    rcases k with _ | n
    · obtain ⟨ned, kon, hkS, hnS, hpcN, hnR, -⟩ := noK rfl rfl
      have hk0 : meanKonst env b Option.none = Option.none := rfl
      rw [hk0] at hrun
      dsimp only at hrun
      rw [hnR] at hrun
      dsimp only at hrun
      exact ⟨ned, kon, hkS, hnS, hpcN, _, _, hrun⟩
    · cases pu with
      | false =>
        have hk0 : meanKonst env b (some n) = Option.none := by
          show (if env.pure b = true then some n else Option.none) = Option.none
          rw [hpuR, if_neg Bool.false_ne_true]
        obtain ⟨ned, kon, hkS, hnS, hpcN, hnR, -⟩ := noK hpuS hk0
        rw [hk0] at hrun
        dsimp only at hrun
        rw [hnR] at hrun
        dsimp only at hrun
        exact ⟨ned, kon, hkS, hnS, hpcN, _, _, hrun⟩
      | true =>
        have hk0 : meanKonst env b (some n) = some n := by
          show (if env.pure b = true then some n else Option.none) = some n
          rw [hpuR, if_pos rfl]
        rw [hk0] at hrun
        dsimp only at hrun
        exact ⟨NeedOrd.none, true, hpuS, fun r => by rw [if_pos rfl]; rfl, trivial, _, _, hrun⟩
  clear hrun
  obtain ⟨sb, hsb⟩ := hsp ned
  have hsbR : snd p ned = sb := hsn _ _ _ hsb
  obtain ⟨subNed, s0, e0, hrun1⟩ := bind_some hrunC
  obtain ⟨g0, f0, rfl⟩ := liftS_inv e0
  obtain ⟨hord, b0⟩ := allocRegs_ord ned f0
  have I0 : StI ρ rs ({ st with g := g0 } : GenSf TM) := hI.gen (by omega)
  obtain ⟨next, s1, e1, hrun2⟩ := bind_some hrun1
  obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
  obtain ⟨nex2, s2, e2, hrun3⟩ := bind_some hrun2
  obtain ⟨g2, eP, rfl⟩ := liftS_inv e2
  obtain ⟨gol, rs1, ρ1, eS1, le1, R1, I1, okg, sof1, id1, bo1, fr1, O1⟩ :=
    hint_pre (st := ({ st with g := g0 } : GenSf TM)) (K := K) hG hgo I0
      (fun x hx => ⟨by have := (hfr x hx).1; show x.o < g0.bo; omega, (hfr x hx).2⟩) hO
      (fun lb h => ⟨by have := (hth lb h).1; show lb < g0.bo; omega, (hth lb h).2⟩) hsq hsn eS eP
  have bo1' : g0.bo ≤ g2.bo := bo1
  obtain ⟨epil, s3, e3, hrun4⟩ := bind_some hrun3
  obtain ⟨g3, eE, rfl⟩ := liftS_inv e3
  obtain ⟨rfl, hb3'⟩ := emit_inv eE
  have hb3 : g3.bo = g2.bo + 1 := hb3'
  clear hb3'
  obtain ⟨nexFol, s4, e4, hrun5⟩ := bind_some hrun4
  obtain ⟨nexFol', s5, e5, hrun6⟩ := bind_some hrun5
  obtain ⟨g5, eB, rfl⟩ := liftS_inv e5
  obtain ⟨lf, rsq, ρ', eS2, le2, R3, I3, ok3, fr3, O3, bo3, id3, K3, sf3, thF⟩ :=
    hint_fol (sC := ({ st with g := g3 } : GenSf TM)) (K := K) hQ R1 okg
      (I1.gen (g' := g3) (by show g2.bo ≤ g3.bo; omega))
      (fun x hx => ⟨by have := (fr1 x hx).1; show x.o < g3.bo; omega, (fr1 x hx).2⟩) O1
      (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
      (thOK_fresh (st := ({ st with g := g2 } : GenSf TM)) I1.lab (by show g2.bo < g3.bo; omega)) e4 eB
  have bo3' : g3.bo ≤ g5.bo := bo3
  obtain ⟨prol, s6, e6, hrun7⟩ := bind_some hrun6
  obtain ⟨g6, eE6, rfl⟩ := liftS_inv e6
  obtain ⟨rfl, hb6'⟩ := emit_inv eE6
  have hb6 : g6.bo = g5.bo + 1 := hb6'
  clear hb6'
  obtain ⟨nexArg, sA, eA, hrun8⟩ := bind_some hrun7
  rw [hsbR] at eA
  have I6 : StI ρ' ({ rsq with idg := rsq.idg + 1 } : Comp.RSt LS)
      ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM) :=
    I3.gen (g' := g6) (by show g5.bo ≤ g6.bo; omega)
  have fr6 : ∀ x ∈ nexFol'.laz.ents, x.o < g6.bo ∧ sureEmpty x.sure = false :=
    fun x hx => ⟨by have := (fr3 x hx).1; omega, (fr3 x hx).2⟩
  have hK6 : ∀ k ∈ K, k.o < g6.bo := fun k hk => by have := hK k hk; omega
  subst hord
  -- the side of `+run-shape`, from the subject's run on
  have shape : ∀ {l : Laze LS} {rs' : Comp.RSt LS},
      (if sb = true then
          (runShape senv sup p (GoalS.next (nedL (needToOrd subNed))) >>= fun lt =>
            lazeCopyM lt (lazeBound rsq.idg lf)) ⟨rsq.idg + 1, rsq.sofs⟩
        else (runShape senv sup p
            (GoalS.next ⟨SureO.bunt, [⟨rsq.idg + 1, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩) >>= fun lt =>
            lazeCopyM lt (lazeBound rsq.idg lf)) ⟨rsq.idg + 1 + 1, HoonSet.put rsq.sofs (rsq.idg + 1)⟩) =
        some (l, rs') →
      (sb = false → needToOrd subNed ≠ NeedOrd.none) →
      runShape senv sup (Nomm.mean p b q body k) gS rs = some (l, rs') := by
    intro l rs' eL hne
    rw [runShape.eq_def]
    dsimp only
    refine sm_bind eS1 (sm_bind eS2 ?_)
    refine sm_bind (a := rsq.idg) (st1 := ⟨rsq.idg + 1, rsq.sofs⟩) rfl ?_
    refine sm_bind (a := kon) (st1 := ⟨rsq.idg + 1, rsq.sofs⟩) (by rw [hkS]; rfl) ?_
    refine sm_bind (a := needToOrd subNed) (st1 := ⟨rsq.idg + 1, rsq.sofs⟩) (hnS _) ?_
    refine sm_bind (a := sb) (st1 := ⟨rsq.idg + 1, rsq.sofs⟩) (by rw [hsb]; rfl) ?_
    cases sb with
    | true =>
      rw [if_pos rfl] at eL
      refine sm_bind (a := nedL (needToOrd subNed)) (st1 := ⟨rsq.idg + 1, rsq.sofs⟩)
        (by rw [if_pos rfl]; rfl) ?_
      exact eL
    | false =>
      rw [if_neg Bool.false_ne_true] at eL
      have hE : lazeEntNe (⟨rsq.idg + 1, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩ : LazeEnt LS) =
          some ⟨rsq.idg + 1, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩ := by
        unfold lazeEntNe
        rw [if_neg (by simp [sureEmptyO, hne rfl])]
      refine sm_bind (a := ⟨SureO.bunt, [⟨rsq.idg + 1, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩)
        (st1 := ⟨rsq.idg + 1 + 1, HoonSet.put rsq.sofs (rsq.idg + 1)⟩) ?_ eL
      rw [if_neg Bool.false_ne_true]
      refine sm_bind (a := rsq.idg + 1) (st1 := ⟨rsq.idg + 1 + 1, rsq.sofs⟩) rfl ?_
      refine sm_bind (a := ()) (st1 := ⟨rsq.idg + 1 + 1, HoonSet.put rsq.sofs (rsq.idg + 1)⟩) rfl ?_
      refine sm_bind (a := ⟨rsq.idg + 1, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩)
        (st1 := ⟨rsq.idg + 1 + 1, HoonSet.put rsq.sofs (rsq.idg + 1)⟩) (by rw [hE]; rfl) rfl
  cases sb with
  | true =>
    rw [if_pos rfl] at eA
    have eA' : some ((⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 g5.bo⟩ : NextL LS),
        ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM)) = some (nexArg, sA) := eA
    cases eA'
    obtain ⟨l, rs', ρ'', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
      walk_last (rs := ({ rsq with idg := rsq.idg + 1 } : Comp.RSt LS))
        (s := ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM)) (K := K) hP
        (gS1 := GoalS.next (nedL (needToOrd subNed)))
        (gL1 := CGoalL.next (Lazy.ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 g5.bo))
        (GoalR.next _ (relB_sure rfl (fun _ => Iff.rfl) rfl)) (lazeOK_ned _ (Pc.norm hpcN))
        (fun e he => absurd he List.not_mem_nil) R3 ok3 I6 fr6 O3 hK6
        (fun lb hlb => by
          rw [List.mem_singleton.1 hlb]
          exact thOK_fresh (st := ({ s4 with g := g5 } : GenSf TM)) I3.lab (by show g5.bo < g6.bo; omega)) hrun8
    have boL' : g6.bo ≤ st'.g.bo := boL
    have idL' : rsq.idg + 1 ≤ rs'.idg := idL
    have eSh := shape (by rw [if_pos rfl]; exact eL) (fun h => (by cases h))
    refine ⟨l, rs', ρ'', eSh, (le1.trans le2).trans leL, RL, IL, lazeOK_final hs hsup hgo eSh, frL, OL,
      by omega, by omega, fun k hk => by rw [KL k hk]; exact K3 k hk, fun i hi => ?_, thL⟩
    rw [sfL i (by show i < rsq.idg + 1; omega)]
    show sofsHas rsq.sofs i = _
    rw [sf3 i (by omega), sof1]
  | false =>
    rw [if_neg Bool.false_ne_true] at eA
    obtain ⟨u, s7, e7, e8⟩ := bind_some eA
    have h7 : ∃ c, some ((), ({ ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM) with
        soft := HoonMap.put s4.soft g5.bo c } : GenSf TM)) = some (u, s7) := ⟨_, e7⟩
    obtain ⟨c7, e7'⟩ := h7
    cases e7'
    have I7 : StI ρ' ({ rsq with idg := rsq.idg + 1 } : Comp.RSt LS)
        ({ ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM) with
          soft := HoonMap.put s4.soft g5.bo c7 } : GenSf TM) :=
      I6.withTop I6.lab (Nat.le_refl _) (fun x hx => by
        have hx' : g6.bo ≤ x := hx
        show HoonMap.get (HoonMap.put s4.soft g5.bo c7) x = Option.none
        rw [HoonMap.get_put, if_neg (by omega)]
        exact I6.top x hx')
    obtain ⟨n, o, h, rfl, ID, OD, hnge, hnlt, boD, thD, KD, hsnD, hse⟩ :=
      bond_step (K := nexFol'.laz.ents ++ K) I7 O3
        (fun k hk => by
          rcases List.mem_append.1 hk with hk | hk
          · exact (fr6 k hk).1
          · exact hK6 k hk) (by show g5.bo < g6.bo; omega) e8
    have hne := ord_ne_of_sure hse
    have boD' : g6.bo ≤ sA.g.bo := boD
    have hnge' : g6.bo ≤ n := hnge
    obtain ⟨Ib, Rb, okb, sfb, -⟩ := birth_rel (c := o) ID hsnD rfl hpcN hne
    have R3' : RelB (HoonSet.put rsq.sofs (rsq.idg + 1)) sA.sofp (ρ'.addMs (rsq.idg + 1) o)
        (lazeBound rsq.idg lf) nexFol'.laz :=
      R3.move (Rens.le_addMs _ _ _) (fun x hx => sfb x.o (ok3.ent x hx).2.2)
        (fun x hx => KD x (List.mem_append_left _ hx))
    obtain ⟨l, rs', ρ'', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
      walk_last (rs := ⟨rsq.idg + 1 + 1, HoonSet.put rsq.sofs (rsq.idg + 1)⟩) (s := sA) (K := K) hP
        (gS1 := GoalS.next ⟨SureO.bunt, [⟨rsq.idg + 1, [], ⟨needToOrd subNed, HoonSet.empty⟩⟩]⟩)
        (gL1 := CGoalL.next ⟨Sure.bunt, [⟨n, [], ⟨subNed, HoonSet.empty⟩⟩]⟩ (jmp0 h))
        (GoalR.next _ Rb) okb
        (fun x hx => by
          have hx' : x ∈ [(⟨n, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] := hx
          rw [List.mem_singleton.1 hx']
          exact ⟨hnlt, hse⟩)
        R3' (ok3.mono (Nat.le_succ _)) Ib
        (fun x hx => ⟨by have := (fr6 x hx).1; omega, (fr6 x hx).2⟩) OD
        (fun k hk => by have := hK6 k hk; omega)
        (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact thD) hrun8
    have boL' : sA.g.bo ≤ st'.g.bo := boL
    have idL' : rsq.idg + 1 + 1 ≤ rs'.idg := idL
    have eSh := shape (by rw [if_neg Bool.false_ne_true]; exact eL) (fun _ => hne)
    refine ⟨l, rs', ρ'', eSh, ((le1.trans le2).trans (Rens.le_addMs _ _ _)).trans leL, RL, IL,
      lazeOK_final hs hsup hgo eSh, frL, OL, by omega, by omega,
      fun k hk => (KL k hk).trans ((KD k (List.mem_append_right _ hk)).trans (K3 k hk)), fun i hi => ?_, thL⟩
    rw [sfL i (by show i < rsq.idg + 1 + 1; omega), sfb i (by show i < rsq.idg + 1; omega)]
    show sofsHas rsq.sofs i = _
    rw [sf3 i (by omega), sof1]

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms bond_step
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_mean
