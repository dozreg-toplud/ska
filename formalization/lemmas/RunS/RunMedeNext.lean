import lemmas.RunS.RunMede
import lemmas.RunS.RunFrontVSite

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for `[%1 k]` toward a goal with a need: the case of `+mede` (track RN1, 2026-12-10)

Section 4 of `RunMede.lean`, moved here unchanged on 2026-12-23 (track W, a pure move): `fills_mede_key`,
`mede_next` (the case), `mede_law`, `one_next_S` (`mono` `|`), `one_next`, `one_next_H` (`mono` `&`).  The site
`mede_next` has to be above the gate kit of the view (`RunFrontV.lean`, `RunFrontVSite.lean`), which imports
`RunMede.lean` for `Wk`, `WalkPre` and `mede_gate`.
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

/-! ## 4. The case -/

/-- The requests at the goal's target on the side of (RUN) that has them all (the need's sure part, its entries
there, the riders, the other frames) against the two blocks of the other side: the new block (`*sure`, the sure
parts of the riders, then the ops for the sure part of the need) and the target (the entries of the riders, the
other frames, then the ops for the entries of the need). -/
theorem fills_mede_key (m : Regs) (B S S' : Req) (RS RS' Rt REt Ft Et : List Req)
    (hB : ∀ m, fillReq m B = some m) (hS : ∀ m, fillReq m S = fillReq m S')
    (hRS : ∀ m, fills m RS = fills m RS') (hR : ∀ m, fills m (RS' ++ REt) = fills m Rt)
    (hap1 : ∀ q ∈ RS, ∀ e ∈ [S'], ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hap2 : ∀ q ∈ RS ++ (REt ++ Ft), ∀ e ∈ Et, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) :
    fills m (S :: (Et ++ (Rt ++ Ft))) =
      (fills m ((B :: RS) ++ [S'])).bind (fun a1 => fills a1 ((REt ++ Ft) ++ Et)) := by
  have e1 : fills m ((B :: RS) ++ [S']) = (fillReq m S').bind (fills · RS) := by
    rw [List.cons_append, fills_cons, hB]
    simp only [Option.bind_some]
    rw [fills_swap RS [S'] m hap1]
    show fills m (S' :: RS) = _
    rw [fills_cons]
  rw [e1, fills_cons, hS, Option.bind_assoc]
  congr 1; funext m1
  rw [← fills_append, ← List.append_assoc RS (REt ++ Ft) Et, fills_swap (RS ++ (REt ++ Ft)) Et m1 hap2,
    fills_append m1 Et (Rt ++ Ft), fills_append m1 Et (RS ++ (REt ++ Ft))]
  congr 1; funext m2
  rw [← List.append_assoc RS REt Ft, fills_append m2 Rt Ft, fills_append m2 (RS ++ REt) Ft]
  congr 1
  rw [fills_append m2 RS REt, hRS, ← fills_append, hR]

/-- **(RUN) for `[%1 k]` toward `[%next laz th]`: the law of `+mede`**, whatever soft calls are open, toward a
need with no entry at a soft label. -/
theorem mede_next (env : CallEnv) (code : Bell → Option Nomm) (k : Noun) (laz : Lazy LS) (th : Jmp)
    (sa : GenSf TM) (gb : Gen TM) (o : Nat) (hm : medeL th k laz sa.g = some (o, gb))
    (hok : StOK sa) (hG : GoalN sa laz th) (hns : NoSoftEnt sa laz) (region : List Nat) :
    PostN sa ⟨gb, sa.soft, sa.sofp⟩ laz th region ⟨ofSure Sure.bunt, jmp0 o⟩ ∧
      RunEqNA ans gul env code sup (Nomm.n1 k) laz th sa ⟨gb, sa.soft, sa.sofp⟩ ⟨ofSure Sure.bunt, jmp0 o⟩ := by
  cases th with
  | mk targs tt =>
  have hta : targs = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have htlt : tt < sa.g.bo := htl.1
  have hok1 : StOK (hopS sa ⟨[], tt⟩) := StOK_emit hok _
    (by intro t ht; simp [finTargets] at ht; subst ht; exact htlt)
    (by simp [Opt.blockDefs]) (by simp [Opt.finRegs, Opt.jmpRegs])
    (by intro t ht; simp [finTargets] at ht; subst ht; exact hG.th_soft)
  -- `+mede`: the new block, then the walk
  have hm' : walkLazy (medeGate k) sa.g.bo laz (hopS sa ⟨[], tt⟩).g = some ((), gb) ∧ o = sa.g.bo := by
    unfold medeL at hm
    obtain ⟨o', g1, he, hm⟩ := bindC_some hm
    have he' : emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ sa.g = some (sa.g.bo, (hopS sa ⟨[], tt⟩).g) := by
      simp [emit, oo, emir, emitS, hopS, hok.nodrop, bind, StateT.bind, pure, StateT.pure]
    rw [he'] at he
    cases he
    have hm2 : (if (hopS sa ⟨[], tt⟩).g.drop = true then (pure sa.g.bo : CM TM Nat) else
        (walkLazy (medeGate k) sa.g.bo laz >>= fun _ => pure sa.g.bo)) (hopS sa ⟨[], tt⟩).g = some (o, gb) := hm
    rw [if_neg (by rw [hok1.nodrop]; simp)] at hm2
    obtain ⟨u, g2, hw, hp⟩ := bindC_some hm2
    have hp' : some (sa.g.bo, g2) = some (o, gb) := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hm'
  have hregs : regsOf (about k sa.g.bo laz whole) = lazyRegs laz := regsOf_about k _ laz whole
  obtain ⟨⟨L', K0, hRf, hwk⟩, _⟩ := walk_wk (mede_gate sa.g.re k) sa.g.bo laz (hopS sa ⟨[], tt⟩).g gb hw trivial
    ⟨hok1.nodrop, Nat.le_refl _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hL' : L' = about k sa.g.bo laz whole := hRf.whole (fun q hq => by
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hq; rfl)
  subst hL'
  have hre : sa.g.re ≤ gb.re := hwk.re_le
  have hgb_bo : gb.bo = sa.g.bo + 1 := hwk.bo
  -- the open code of the new state
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy gb.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM (hopS sa ⟨[], tt⟩).g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact hwk.unpM hok1 x
  have hsemK : ∀ x, OpsSem sa.g.re (fun _ => True) (K x) ((about k sa.g.bo laz whole).filter (·.o == x)) := by
    intro x; rw [hKdef]; exact hwk.sem x
  have hunp1 : ∀ x, HoonMap.get (unpM (hopS sa ⟨[], tt⟩).g) x =
      if x = sa.g.bo then some ⟨[], [], Termin.hop ⟨[], tt⟩⟩ else HoonMap.get (unpM sa.g) x := by
    intro x
    show HoonMap.get (unpM (emitS sa ⟨[], [], Termin.hop ⟨[], tt⟩⟩).g) x = _
    rw [get_unpM_emitS]
    rfl
  have hget_new : HoonMap.get (unpM gb) sa.g.bo = some ⟨[], K sa.g.bo, Termin.hop ⟨[], tt⟩⟩ := by
    rw [hunp, hunp1, if_pos rfl]; simp
  have hget_old : ∀ x, x ≠ sa.g.bo → HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM sa.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x hx; rw [hunp, hunp1, if_neg hx]
  -- the blocks of the entries of the need are old
  have hlt_o : ∀ q ∈ entries (A 0) laz whole, q.o < sa.g.bo := fun q hq => EntAt.lt hok (hG.ent q hq)
  -- no entry of the need is at the block of a bond
  have hnb : ∀ q ∈ entries (A 0) laz whole, HoonMap.get sa.soft q.o = none := by
    intro q hq
    rcases hG.ent q hq with ⟨_, h⟩ | h
    · exact h
    · rw [hns.entries hq] at h; cases h
  have hlt_k : ∀ q ∈ entries k laz whole, q.o < sa.g.bo := by
    intro q hq
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    rw [← ho]; exact hlt_o q' hq'
  have fA : ∀ x, x ≠ sa.g.bo →
      (about k sa.g.bo laz whole).filter (·.o == x) = (entries k laz whole).filter (·.o == x) := by
    intro x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  have fAo : (about k sa.g.bo laz whole).filter (·.o == sa.g.bo) = [⟨sa.g.bo, laz.sure, k, whole⟩] := by
    rw [about_eq, filter_cons_eq (⟨sa.g.bo, laz.sure, k, whole⟩ : Req),
      filter_o_nil (fun q hq => Nat.ne_of_lt (hlt_k q hq))]
  have hnoK : ∀ x, x < sa.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → K x = [] := by
    intro x hx hq
    rw [hKdef, hwk.nil x (by
      rw [fA x (Nat.ne_of_lt hx)]
      exact filter_o_nil (fun q hq' => by
        obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
        rw [← ho]; exact hq q' hq''))]
    rfl
  have hpost : PostN sa ⟨gb, sa.soft, sa.sofp⟩ laz ⟨[], tt⟩ region ⟨ofSure Sure.bunt, jmp0 sa.g.bo⟩ := by
    refine ⟨⟨⟨?ok, ?bo, hre, ?frame, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun x hx => hwk.cond_old x hx, ?keep, ?front, rfl, Or.inl (Nat.le_refl _), ⟨_, hget_new, rfl⟩, ?ent, EntReg.ofSure _ _ _,
      hok.soft_none (Nat.le_refl _), ?regs, ?nodup,
      ?ncond, ?cond, ?tags, ?enttag, (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl, ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _,
      fun q hq => (by cases hq), ReqOld.of_eq (fun _ _ => rfl), fun _ _ => rfl,
      (Defs.emit hok (R := fun x => x ∈ lazyRegs laz) ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (by simp [Opt.blockDefs])).trans
        (Defs.prepU (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl K hunp (fun x p hp d hd => by
          rw [hKdef] at hp
          have := hwk.defsK x p hp d hd
          rw [hregs] at this; exact this)) (Nat.le_refl _) (fun _ _ h => h),
      Once.bunt _, OwnP.ofAll hok (OwnAll.sameF rfl ?bfr) (fun _ => rfl) (fun q hq => by cases hq), fun _ _ _ _ => mede_vw hw hok hG hns⟩,
      (Jmps.emit sa (T := fun t => t = tt) ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (fun t ht => by
        simp [finTargets] at ht; exact Or.inr ht)).trans (T' := NoT)
        (Jmps.prepU (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl K hunp) (Nat.le_succ _)
        (fun _ _ h => h.elim),
      fun h => (h.emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (fun hm => by
        have e : sa.g.bo = tt := List.mem_singleton.1 hm; omega)).prepU
        (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl K hunp,
      fun _ => EJ.hopPrep (s' := ⟨gb, sa.soft, sa.sofp⟩) hok ⟨[], tt⟩ htlt rfl K hunp,
      fun hs => BornP.same hs (by rfl) _, fun h => ChainN.ofSame h rfl, fun h => (h.emitHop hok.toLab [] rfl htlt (par_nil_of_unp ⟨bt, hbt, hpar⟩) hG.cel.thC).wk hok1 hwk rfl rfl (celLab_about (fun q hq => (hG.cel.entC q hq).emitS_old (hlt_o q hq) _) k (CelLab.emitS_new sa opsCel_nil) whole) (defFresh_about_emit hG.defFresh k _ whole _), (CelKeep.emitS sa _).trans (hwk.celKeep rfl) (Nat.le_succ _), (ParKeep.emitS sa _).trans (hwk.parKeep rfl) (Nat.le_succ _), CelG.ofSure _ (hwk.celKeep (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl sa.g.bo (Nat.lt_succ_self _) (CelLab.emitS_new sa opsCel_nil))⟩, ?fam, ?names⟩
    case names =>
      -- the pass of (NAMES): the hop block names no register; the walk of the gate at blocks
      intro x ep hx hr hep he hq
      have q0 : Quiet (hopS sa ⟨[], tt⟩) ep x := hq.emit hok hep _ (by
        simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs])
      have W := WalkQ.lazy (medeGate_quiet k) hok1 hw (fun _ hf => hf.elim)
        ⟨Nat.lt_succ_self _, Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _)),
          fun y hy => ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩,
          lazyRegs_nodup_sure hG.nodup⟩
        (fun e he' => by
          have h0 := hG.entPre0 hok he' (hns e he')
          exact ⟨Nat.lt_succ_of_lt h0.1, h0.2.1, h0.2.2.1, h0.2.2.2⟩)
      exact W.quiet ep x hx (fun h => h.elim hr (fun hf => hf)) (Nat.lt_succ_of_lt hep)
        (fun h => h.elim (fun e => by omega) (fun ⟨e, he', e2⟩ =>
          he ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he', rfl⟩, e2⟩)) q0
    case fam =>
      -- the pass of (HOME): the hop block names no register; the walk of the gate at blocks
      rintro ⟨hH, hGF, hPF⟩
      have G0 : GateFam sa (hopS sa ⟨[], tt⟩).g := GateFam.emit hH hok _ hok1 (fun x hx => by
        simp [Opt.finRegs, Opt.jmpRegs] at hx)
      have G1 : GateFam (hopS sa ⟨[], tt⟩) gb :=
        GateFam.lazy (medeGate_leaf k) hok1 G0.home hw (fun _ hf => hf.elim)
          ⟨Nat.lt_succ_self _, Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _)),
            fun y hy => (hG.sureReg hGF y hy).next G0, lazyRegs_nodup_sure hG.nodup⟩
          (fun e he => (hG.entPre hok hGF he (hns e he)).next G0)
      exact ⟨FamG.ofSureFree G1.home (fun x hx => by cases hx), G0.fr.trans G1.fr G0.re_le⟩
    case tags =>
      intro o _
      show HoonMap.get gb.tags o = _
      rw [hwk.tags]; rfl
    case enttag => intro q hq; cases hq
    case cond =>
      intro x e h
      rcases hwk.cond_new x e h with h' | ⟨_, _, _, _, _, hQ, _⟩
      · exact Or.inl h'
      · exact hQ.elim
    case ok => exact hwk.ok hok1 ⟨fun o c hc => ⟨hwk.nil _ (by
      have hlt : c.plain < sa.g.bo := hok.plain_lt (o := o) hc
      rw [fA _ (Nat.ne_of_lt hlt)]
      exact filter_o_nil (fun q hq' => by
        obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
        rw [← ho]; exact (hG.own.ent q' hq'' o c hc).2.1)), hwk.nil _ (by
      have hlt : c.last < sa.g.bo := hok.last_lt (o := o) hc
      rw [fA _ (Nat.ne_of_lt hlt)]
      exact filter_o_nil (fun q hq' => by
        obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
        rw [← ho]; exact (hG.own.ent q' hq'' o c hc).1))⟩, fun o c hc p hp => (by
      have hc' : HoonMap.get sa.soft o = some c := hc
      have hlt : o < sa.g.bo := Nat.lt_of_not_le (fun h => by rw [hok.soft_none h] at hc'; cases hc')
      have e : K0 o = [] := hwk.nil _ (by
        rw [fA _ (Nat.ne_of_lt hlt)]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; intro e
          have := EntAt.soft_none hok (hG.ent q' hq'')
          rw [e, hc'] at this; cases this))
      rw [e] at hp; cases hp)⟩
    case bo => show sa.g.bo ≤ gb.bo; omega
    case frame =>
      intro x hx _ hq _
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hnoK x hx hq]
      cases HoonMap.get (unpM sa.g) x <;> rfl
    case bfr =>
      intro x c hc
      have hx := hok.key_lt hc
      have hq : ∀ q ∈ entries (A 0) laz whole, q.o ≠ x := fun q hq e => by
        have := (hG.ent q hq).soft_none hok
        rw [e, hc] at this; cases this
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hnoK x hx hq]
      cases HoonMap.get (unpM sa.g) x <;> rfl
    case keep =>
      intro x b hb
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨⟨b.par, K x ++ b.body, b.fin⟩, ?_, rfl⟩
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case front =>
      intro x b _ hb _
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨K x, ?_⟩
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case ent => intro q hq; cases hq
    case regs => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
    case nodup => show (lazyRegs (ofSure (Sure.bunt : Sure LS))).Nodup; rw [lazyRegs_bunt]; exact List.nodup_nil
    case ncond => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
  refine ⟨hpost, ?_⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA _ _ _ _ hS
  refine ⟨whole, ?_⟩
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
    show RunSpec.blur (RunS (gul := gul) w ⟨gb, sa.soft, sa.sofp⟩ ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
        | some (Tone.zero v) => RunSpec.KS (gul := gul) w sa (CGoalL.next laz ⟨[], tt⟩) v whole rs
        | x => x)
    have href : nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) = some (Tone.zero k) := rfl
    rw [href]
    show RunSpec.blur (RunS (gul := gul) w ⟨gb, sa.soft, sa.sofp⟩ ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (RunS (gul := gul) w sa ⟨[], tt⟩ (about k tt laz whole ++ riders tt rs))
    rw [RunS_eq, RunS_eq]
    have hW' : WOld w sa (rs.map (·.1)) := ⟨hW.store, fun q hq => ⟨(hW.frames q hq).1, fun r hr =>
      ⟨((hW.frames q hq).2 r hr).1, fun l hl => ((hW.frames q hq).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
    have hRE := hN.ridersE_lt hok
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
    -- the requests at each block
    have fq'o : ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter
        (·.o == sa.g.bo) = ⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs := new_block_reqs hok w subj f rs hW' hN
    have fq'x : ∀ x, x ≠ sa.g.bo →
        ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == x) =
          (ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
      intro x hx
      rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx),
        List.nil_append, List.filter_append, riders_at_other _ _ rs hx]
    have fqx : ∀ x, x ≠ tt → ((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == x) =
        (entries k laz whole).filter (·.o == x) ++ ((ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
      intro x hx
      rw [about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
        List.filter_append, riders_at_other _ _ rs hx, List.append_assoc]
    have fqt : ((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt) =
        ⟨tt, laz.sure, k, whole⟩ :: ((entries k laz whole).filter (·.o == tt) ++
          ((riders tt rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt))) := by
      rw [about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨tt, laz.sure, k, whole⟩ : Req),
        List.filter_append, List.filter_append, List.append_assoc]
    have hs_o : OpsSem sa.g.re (fun _ => True) (K sa.g.bo) [⟨sa.g.bo, laz.sure, k, whole⟩] := by
      rw [← fAo]; exact hsemK sa.g.bo
    have hs_x : ∀ x, x ≠ sa.g.bo →
        OpsSem sa.g.re (fun _ => True) (K x) ((entries k laz whole).filter (·.o == x)) := by
      intro x hx
      rw [← fA x hx]; exact hsemK x
    have httbo : tt ≠ sa.g.bo := Nat.ne_of_lt htlt
    -- the key equation at the target
    have hkey : fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt)) =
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
    have hsucc : ∀ j ∈ Opt.getJmps bt.fin, j.there < sa.g.bo ∧ rank j.there < rank tt := by
      intro j hj
      exact htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    have hreg : ∀ x b, (x < sa.g.bo ∧ rank x < rank tt) → HoonMap.get (unpM sa.g) x = some b →
        RegsBelow sa.g.re b ∧ ∀ j ∈ Opt.getJmps b.fin, j.there < sa.g.bo ∧ rank j.there < rank tt := by
      intro x b hx hb
      refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
      have := (unpM_targets hok rank hrank hb).2 j.there (by
        rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
    have hE : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → ∀ (st : σ) (tr : Trace) (a a' : Regs),
        Agree sa.g.re a a' →
        EntryRel w.O gul sa.g.re (fun _ => True) (K x) st tr
          (fills a (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == x))) a'
          (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == x)) := by
      intro x hx st tr a a' hA
      have hxo : x ≠ sa.g.bo := Nat.ne_of_lt hx.1
      have hxt : x ≠ tt := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
      rw [fqx x hxt, fq'x x hxo]
      refine entryRel_of_sem (hs_x x hxo) w.O gul st tr _ _ _ a a' (FRel.fills _ hA) (fun _ _ => trivial)
        (fills_swap _ _ a ?_)
      intro q hq e he r hr hr'
      have hin := inLaz q (List.mem_filter.1 hq).1 r hr
      rcases List.mem_append.1 he with he | he
      · exact outE e (List.mem_filter.1 he).1 r hr' hin
      · exact outF e (List.mem_filter.1 he).1 r hr' hin
    have hT1 : EntryRel w.O gul sa.g.re (fun _ => True) (K sa.g.bo) w.st w.trace
        (fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++ [⟨sa.g.bo, laz.sure, k, whole⟩])) w.store
        (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == sa.g.bo)) := by
      rw [fq'o]
      exact entryRel_of_sem hs_o w.O gul w.st w.trace _ _ _ w.store w.store (FRel.fills _ (Agree.refl _ _))
        (fun _ _ => trivial) rfl
    -- the requests at soft labels are those of the riders and of the other frames, on both sides
    have htno : HoonMap.get sa.sofp tt = none := hok.not_label (by rw [hbt]; rfl)
    have hlab' : labs sa ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames) =
        labs sa (ridersE rs) ++ labs sa w.frames := by
      rw [labs_append, labs_append, labs_riders (hok.sofp_none (Nat.le_refl _)) rs,
        labs_nil_of (fun q hq => by
          rw [about_eq, entries_ofSure, List.mem_singleton] at hq
          rw [hq]; exact hok.sofp_none (Nat.le_refl _)), List.nil_append]
    have hlab : labs sa ((about k tt laz whole ++ riders tt rs) ++ w.frames) =
        labs sa (ridersE rs) ++ labs sa w.frames := by
      rw [labs_append, labs_append, labs_riders htno rs,
        labs_nil_of (fun q hq => by
          rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact htno
          · exact hns.entries hq), List.nil_append]
    have hregL : ∀ q ∈ labs sa ((about k tt laz whole ++ riders tt rs) ++ w.frames),
        ∀ r ∈ flattenNeed q.sur.ned, r < sa.g.re := by
      intro q hq r hr
      rw [hlab] at hq
      rcases List.mem_append.1 hq with hq | hq
      · have hq' := (List.mem_filter.1 hq).1
        simp only [ridersE, List.mem_flatMap] at hq'
        obtain ⟨rd, hrd, he⟩ := hq'
        obtain ⟨q', hq'', _, hs⟩ := entries_o he
        exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r (mem_lazyRegs.2 (Or.inr ⟨q', hq'', by rw [hs]; exact hr⟩))
      · exact ((hW.frames q (List.mem_filter.1 hq).1).2 r hr).1
    have hXC : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → HookOK sa.g.re (fun _ => True)
        (fun x => x < sa.g.bo ∧ rank x < rank tt) K
        (softX w.O gul sa ((about k tt laz whole ++ riders tt rs) ++ w.frames))
        (softX w.O gul ⟨gb, sa.soft, sa.sofp⟩
          ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames)) x := fun x hx =>
      hookOK_of (s' := ⟨gb, sa.soft, sa.sofp⟩) hok (Nat.le_refl _) (Stable.true _) _ K w.O gul (fun _ _ => rfl)
        (fun y hy => hwk.cond_old y hy)
        (fun y e hy he => hnoK y hy.1 (fun q hq hqy => by rw [← hqy, hnb q hq] at he; cases he))
        (fun y e _ _ => (pend_sofp (s' := ⟨gb, sa.soft, sa.sofp⟩) (s := sa) rfl _ _).trans
          (pend_of_labs (hlab'.trans hlab.symm) _)) hregL
        (fun y e hy he hk => ⟨hok.soft.out y e he hk, Nat.lt_trans (hrankS y e he hk) hy.2⟩) x hx
    have app := runSoft_hop_prep (N := sa.g.re) (O := w.O) (scry := gul) (bl := unpM sa.g) (bl' := unpM gb)
      (X := softX w.O gul sa ((about k tt laz whole ++ riders tt rs) ++ w.frames))
      (X' := softX w.O gul ⟨gb, sa.soft, sa.sofp⟩
        ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames))
      (rq := (about k tt laz whole ++ riders tt rs) ++ w.frames)
      (rq' := (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames)
      (fun x => x < sa.g.bo ∧ rank x < rank tt) K sa.g.bo tt (K sa.g.bo) bt
      hget_new (softX_inert (hok.soft_none (Nat.le_refl _))) hbt hpar (by rw [hget_old tt httbo, hbt]; rfl)
      (unpM_regs hok hbt) ⟨softX_inert hG.th_soft, softX_inert hG.th_soft⟩ hsucc
      (fun x hx => hget_old x (Nat.ne_of_lt hx.1)) hreg hE hXC w.st w.store w.trace
    cases hX : fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++
        [⟨sa.g.bo, laz.sure, k, whole⟩]) with
    | none =>
      rw [hX] at hT1
      refine app none hT1 ?_
      show fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt)) = none
      rw [hkey, hX]; rfl
    | some a1 =>
      rw [hX] at hT1
      refine app (some a1) hT1 ?_
      show ∀ a1', Agree sa.g.re a1 a1' →
        EntryRel w.O gul sa.g.re (fun _ => True) (K tt) w.st w.trace
          (fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt))) a1'
          (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == tt))
      intro a1' hA
      rw [fq'x tt httbo, hkey, hX]
      exact entryRel_of_sem (hs_x tt httbo) w.O gul w.st w.trace _ _ _ a1 a1' (FRel.fills _ hA)
        (fun _ _ => trivial) rfl

/-- (RUN) for a run that is `+mede` in `CMS`, then the need `*sure` at the new block. -/
theorem mede_law (env : CallEnv) (code : Bell → Option Nomm) (k : Noun) (laz : Lazy LS) (th : Jmp)
    (f : CMS TM Nat) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    (hT : ∀ (s s' : GenSf TM) (o : Nat), f s = some (o, s') → StOK s → NoSoftEnt s laz →
      s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ medeL th k laz s.g = some (o, s'.g))
    (sa sb : GenSf TM) (nex : NextL LS)
    (h : (f >>= fun o => (pure ⟨ofSure Sure.bunt, jmp0 o⟩ : CMS TM (NextL LS))) sa = some (nex, sb))
    (region : List Nat) (hp : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hns : NoSoftEnt sa laz) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n1 k) laz th sa sb nex ∧
      NoSoftEnt sb nex.laz := by
  obtain ⟨o, s2, h1, h2⟩ := bind_some h
  have h2' : some ((⟨ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s2) = some (nex, sb) := h2
  cases h2'
  obtain ⟨hs, hp', hm⟩ := hT sa sb o h1 hok hns
  cases sb with
  | mk gb sfb spb =>
  have hs' : sfb = sa.soft := hs
  have hp'' : spb = sa.sofp := hp'
  subst hs'; subst hp''
  obtain ⟨hA, hB⟩ := mede_next (gul := gul) env code k laz th sa gb o hm hok hG hns region
  exact ⟨hpre.same (s := sa) rfl hp, hA, hB, NoSoftEnt.ofSure _ _⟩

/-- **(RUN) for `[%1 k]` toward a goal with a need that has no entry at a soft label, `mono` `|`.** -/
theorem one_next_S (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) : RunLawN0A ans gul Ev env snd code sup (Nomm.n1 k) := by
  intro laz th region sa sb nex h hp hok hG hns _
  simp only [runLCS2] at h
  exact mede_law (gul := gul) env code k laz th _ PreOK.envIf (fun s s' o h hok hl => twin_medeL th k laz hok h hl)
    sa sb nex h region hp hok hG hns

/-- (RUN) for `[%1 k]` toward a goal with a need, for `runLCX` over any call law and hint setting. -/
theorem one_next (env : CallEnv) (code : Bell → Option Nomm)
    (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
      Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (k : Noun) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) :
    RunLawNGA ans gul NoSoftEnt pre (fun goal region => liftS (runLCX env call hint sup (Nomm.n1 k) goal region)) env code sup
      (Nomm.n1 k) := by
  intro laz th region sa sb nex h hp hok hG hns _
  simp only [runLCX] at h
  rw [liftS_bind] at h
  exact mede_law (gul := gul) env code k laz th _ hpre
    (fun s s' o h _ _ => ⟨(liftS_soft h).1, liftS_sofp h, (liftS_soft h).2⟩) sa sb nex h region hp hok hG hns

/-- **(RUN) for `[%1 k]` toward a goal with a need, `mono` `&`.** -/
theorem one_next_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k) :=
  RunLawNGA.of_noneE (gul := gul) hE (one_next env code _ _ sup k PreOK.none)

end Formalization.SkaModel.RunSpec
