import lemmas.RunS.RunZero

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (PAST): the law of `+past` (Hoon line 5839), as a step after a run

Track RN1, round of 2026-12-16, Stage 4 (the case `[%2 p q info]`, SPEC-CASES section 5.1).

```
?:  (sure-empty sure.laz.nex)  [nex gen]
?.  (hinted nom code.long-ska)  [nex gen]
=^  o  gen  (emit ~ ~ %hop then.nex)
=.  gen  (set-tag o region)
[%next [*sure [o ~ sure.laz.nex] ents.laz.nex] ~ o]
```

`+past` is called on what a run of `$` handed back, before the run of the nomm `nom` that is computed EARLIER.
Its law is stated here in the form in which every case uses it: a run that has `PostN` and `RunEqNA` (the frame
facts and (RUN) toward a goal with a need) still has them after `+past`, and the need handed back may ride on
the run of `nom` (`rides`): its sure part asks nothing, or `nom` is not hinted.

Contents: `pastS` (the state after the emitting branch), `pastL_cases`, `pastS_get`, `pastS_ok`, `lazyRegs_past`,
`RunNexS_past` (the run from the new block is the run from the old target), `past_thenN`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- The state after `+past` where it emits: a hop to `t` at `bo-gen`, tagged with the region. -/
def pastS (s : GenSf TM) (t : Jmp) (region : List Nat) : GenSf TM :=
  tagS (emitS s ⟨[], [], Termin.hop t⟩) s.g.bo region

/-- The need that `+past` hands back where it emits: the sure part as the entry of the new block. -/
def pastNex (s : GenSf TM) (nex : NextL LS) : NextL LS :=
  ⟨⟨Sure.bunt, ⟨s.g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 s.g.bo⟩

/-- **The two branches of `+past`**: nothing (the sure part asks nothing, or `nom` is not hinted), or the new
block. -/
theorem pastL_cases (cod : Bell → Option Bool) (nex : NextL LS) (nom : Nomm) (region : List Nat) (s s' : GenSf TM)
    (nex' : NextL LS) (hd : s.g.drop = false) (h : liftS (pastL cod nex nom region) s = some (nex', s')) :
    (nex' = nex ∧ s' = s ∧ (sureEmpty nex.laz.sure = true ∨ hinted cod nom = some false)) ∨
    (sureEmpty nex.laz.sure = false ∧ hinted cod nom = some true ∧ s' = pastS s nex.th region ∧
      nex' = pastNex s nex) := by
  unfold pastL at h
  by_cases he : sureEmpty nex.laz.sure = true
  · rw [if_pos he] at h
    simp [liftS, pure, StateT.pure] at h
    exact Or.inl ⟨h.1.symm, h.2.symm, Or.inl he⟩
  · rw [if_neg he] at h
    cases hh : hinted cod nom with
    | none => rw [hh] at h; simp [liftS] at h
    | some b =>
      rw [hh] at h
      cases b with
      | false =>
        simp [liftS, pure, StateT.pure] at h
        exact Or.inl ⟨h.1.symm, h.2.symm, Or.inr rfl⟩
      | true =>
        refine Or.inr ⟨by simpa using he, rfl, ?_⟩
        simp [liftS, emit, oo, emir, setTag, hd, bind, StateT.bind, pure, StateT.pure] at h
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h1.symm⟩
        rw [← h2]
        simp [pastS, tagS, emitS, hd]

theorem pastS_get (s : GenSf TM) (t : Jmp) (region : List Nat) (o : Nat) :
    HoonMap.get (unpM (pastS s t region).g) o =
      if o = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop t⟩) else HoonMap.get (unpM s.g) o := by
  show HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop t⟩).g) o = _
  rw [get_unpM_emitS]

theorem pastS_tags (s : GenSf TM) (t : Jmp) (region : List Nat) (o : Nat) :
    HoonMap.get (pastS s t region).g.tags o = if o = s.g.bo then some region else HoonMap.get s.g.tags o := by
  show HoonMap.get (HoonMap.put s.g.tags s.g.bo region) o = _
  rw [HoonMap.get_put]

/-- **(NAMES) across the block of `+past` at the right end** (Fable 5.2, run 39): the block names nothing. -/
theorem Names.past {sa s : GenSf TM} {R E : Nat → Prop} (h : Names sa s R E) (hok : StOK s)
    (hre : sa.g.re ≤ s.g.re) (hbo : sa.g.bo ≤ s.g.bo) (t : Jmp) (ht : t.args = []) (region : List Nat) :
    Names sa (pastS s t region) R E :=
  h.trans
    (Names.newBare hok (sb := pastS s t region) rfl rfl
      (fun x hx => by rw [pastS_get, if_neg (Nat.ne_of_lt hx)])
      (fun x b hx hb y hy => by
        rw [pastS_get] at hb
        split at hb
        · cases hb
          simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, ht] at hy
        · rw [hok.unpM_none hx] at hb; cases hb) (fun _ => False) (fun _ => False))
    hre hbo (fun _ _ h => h.elim) (fun _ _ h => h.elim)

theorem pastS_ok {s : GenSf TM} (h : StOK s) (t : Jmp) (region : List Nat) (ht : t.there < s.g.bo)
    (ha : t.args = []) (hts : HoonMap.get s.soft t.there = none) : StOK (pastS s t region) := by
  have a := StOK_emit h ⟨[], [], Termin.hop t⟩ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
    (by simp [Opt.finRegs, Opt.jmpRegs, ha]) (by simp [finTargets]; exact hts)
  have d1 := a.dom.tagged s.g.bo region (fun b0 hb t' ht' => by
    have hb' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop t⟩) s.g.bo = some b0 := hb
    rw [HoonMap.get_put, if_pos rfl] at hb'
    cases hb'
    simp [finTargets] at ht'
    subst ht'; exact hts) (fun k c hc => ⟨Nat.ne_of_lt (h.last_lt hc), h.plain_lt hc⟩)
  refine ⟨a.nodrop, a.lab, a.acyc, a.defs, a.cond, a.uses, a.sofp, ?_, d1, ?_, a.zero⟩
  rotate_left
  · exact ⟨a.soft.key, a.soft.out, a.soft.regs, a.soft.req, a.soft.lab, a.soft.epi⟩
  exact
    (fun o x hx => by
      have hx' : HoonMap.get (HoonMap.put s.g.tags s.g.bo region) o = some x := hx
      rw [HoonMap.get_put] at hx'
      show o < s.g.bo + 1
      by_cases h1 : o = s.g.bo
      · omega
      · rw [if_neg h1] at hx'
        have := h.tagl o x hx'; omega)

/-- The registers of the need that `+past` hands back are those of its argument, in the same order. -/
theorem lazyRegs_past (s : GenSf TM) (nex : NextL LS) : lazyRegs (pastNex s nex).laz = lazyRegs nex.laz := by
  simp [lazyRegs, pastNex, about, entries, flattenNeed, Sure.bunt]

theorem entries_past (s : GenSf TM) (nex : NextL LS) (v : Noun) (f : Form) :
    entries v (pastNex s nex).laz f = ⟨s.g.bo, nex.laz.sure, v, f⟩ :: entries v nex.laz f := rfl

/-- A block is no soft label. -/
theorem StOK.blk_sofp_none {s : GenSf TM} (hok : StOK s) {o : Nat}
    (h : (HoonMap.get (unpM s.g) o).isSome = true) : HoonMap.get s.sofp o = none := by
  cases hp : HoonMap.get s.sofp o with
  | none => rfl
  | some p =>
    rw [isSome_unpM, (hok.soft.lab o p hp).2] at h
    cases h

/-- **The run from the block of `+past` is the run from the old target**: the requests of the need handed back
and of the riders at the new block do what the requests of the old need and of the riders do at the old
target. -/
theorem RunNexS_past {s : GenSf TM} (hok : StOK s) (nex : NextL LS) (region : List Nat)
    (ha : nex.th.args = []) {b : Blob} (hb : HoonMap.get (unpM s.g) nex.th.there = some b) (hpar : b.par = [])
    (w : World σ) (subj : Noun) (f : Form) (rs : List Rider)
    (hent : ∀ q ∈ entries (A 0) nex.laz whole, q.o < s.g.bo)
    (bR : ∀ q ∈ ridersE rs, q.o < s.g.bo) (bF : ∀ q ∈ w.frames, q.o < s.g.bo)
    (hRA : RidersApart rs)
    (hap : ∀ r ∈ rs, ∀ x ∈ flattenNeed r.1.sure.ned, x ∉ lazyRegs nex.laz) :
    RunNexS (gul := gul) w (pastS s nex.th region) (pastNex s nex) subj f (riders s.g.bo rs) =
      RunNexS (gul := gul) w s nex subj f (riders nex.th.there rs) := by
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have nt : HoonMap.get s.sofp nex.th.there = none := hok.blk_sofp_none (by rw [hb]; rfl)
  have no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have eo : ∀ q ∈ entries subj nex.laz f, q.o < s.g.bo := fun q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    rw [← ho]; exact hent q' hq'
  have y0 : (entries subj nex.laz f).filter (·.o == s.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := eo x hx; omega)
  have n2 : (riders s.g.bo rs).filter (·.o == s.g.bo) = ridersS s.g.bo rs :=
    riders_at_self _ rs (fun x hx => by have := bR x hx; omega)
  have n3 : w.frames.filter (·.o == s.g.bo) = [] := filter_o_nil (fun x hx => by have := bF x hx; omega)
  have r0 : (riders s.g.bo rs).filter (·.o == nex.th.there) = (ridersE rs).filter (·.o == nex.th.there) :=
    riders_at_other _ _ rs (by omega)
  have hne : ¬ s.g.bo = nex.th.there := by omega
  have ep : entries subj (pastNex s nex).laz f = ⟨s.g.bo, nex.laz.sure, subj, f⟩ :: entries subj nex.laz f := rfl
  have es : (pastNex s nex).laz.sure = Sure.bunt := rfl
  have key := RunS_hop_need (gul := gul) (s' := pastS s nex.th region) hok
    (fun o ho => by rw [pastS_get, if_neg (by omega)]) s.g.bo nex.th.there b
    (by rw [pastS_get, if_pos rfl, renBlob_hop _ _ ha])
    (hok.soft_none (Nat.le_refl _)) hb hpar w w.frames subj f nex.laz rs
    (about subj s.g.bo (pastNex s nex).laz f ++ riders s.g.bo rs) []
    [⟨s.g.bo, Sure.bunt, subj, f⟩] [] ⟨s.g.bo, nex.laz.sure, subj, f⟩
    (by simp [List.filter_append, List.filter_cons, about_eq, ep, es, y0, n2, n3])
    (fun x hx m => by rw [List.mem_singleton.1 hx]; exact fillReq_bunt m _ _ _)
    (fun m => rfl)
    (by simp [List.filter_append, List.filter_cons, about_eq, ep, es, r0, hne])
    (fun m => rfl)
    hRA
    (fun r hr e he x hx hx' => by
      rw [List.append_nil] at he
      exact hap r hr x hx (ent_lazyRegs (List.mem_filter.1 he).1 x hx'))
    (fun x hx hxt m => by
      have r1 : (riders s.g.bo rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
        riders_at_other _ _ rs (by omega)
      have r2 : (riders nex.th.there rs).filter (·.o == x) = (ridersE rs).filter (·.o == x) :=
        riders_at_other _ _ rs hxt
      have hne1 : ¬ s.g.bo = x := by omega
      have hne2 : ¬ nex.th.there = x := fun e => hxt e.symm
      congr 1
      simp [List.filter_append, List.filter_cons, about_eq, ep, es, r1, r2, hne1, hne2])
    (fun x hx => HSame.of_labs rfl rfl rfl (by
      have ls : ∀ l, labs (pastS s nex.th region) l = labs s l := fun _ => rfl
      simp only [ls]
      rw [labs_append, labs_append, labs_append, labs_append, List.nil_append, labs_about no, labs_about nt,
        labs_riders no, labs_riders nt, entries_past]
      have e1 : labs s (⟨s.g.bo, nex.laz.sure, subj, f⟩ :: entries subj nex.laz f) =
          labs s (entries subj nex.laz f) := by
        unfold labs
        rw [List.filter_cons, no]; rfl
      rw [e1]) x)
  rw [RunNexS_eta _ s nex subj f _ ha]
  exact key

/-- A need whose sure part asks nothing may ride on any run. -/
theorem rides_of_empty (cod : Bell → Option Bool) (nom : Nomm) (l : Lazy LS) (h : sureEmpty l.sure = true) :
    rides cod nom l = true := by
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold rides crashFree
  rw [h.1]
  simp only [Bool.true_and, Bool.or_eq_true]
  left
  rw [List.all_eq_true]
  intro a ha
  simp [(HoonSet.small_iff l.sure.lok).1 h.2 a ha]

/-- **(PAST) after a run toward a goal with a need.**  A run of `$` that has the frame facts `PostN` and (RUN)
(`RunEqNA`), and hands back a need in a class given entry by entry, still has them after `+past`, and the need
handed back may ride on the run of `nom`. -/
theorem past_thenN {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {E : GenSf TM → Req → Prop}
    (hE : EntClass E) {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s4 s5 : GenSf TM} {nex0 nex : NextL LS}
    (nom : Nomm) (hoka : StOK sa)
    (P : PostN sa s4 laz th region nex0) (R : RunEqNA ans gul env code sup nm laz th sa s4 nex0) (g : Ents E s4 nex0.laz)
    (h : liftS (pastL env.cod nex0 nom region) s4 = some (nex, s5)) :
    PostN sa s5 laz th region nex ∧ RunEqNA ans gul env code sup nm laz th sa s5 nex ∧ Ents E s5 nex.laz ∧
      rides env.cod nom nex.laz = true ∧ s5.soft = s4.soft ∧ s5.sofp = s4.sofp := by
  rcases pastL_cases _ _ _ _ _ _ _ P.ok.nodrop h with ⟨rfl, rfl, hc⟩ | ⟨he, hh, rfl, rfl⟩
  · refine ⟨P, R, g, ?_, rfl, rfl⟩
    rcases hc with hc | hc
    · exact rides_of_empty _ _ _ hc
    · unfold rides; rw [hc]; simp
  · obtain ⟨bk, hbk, hpar⟩ := P.th_blk
    have ht : nex0.th.there < s4.g.bo := unpM_lt P.ok (by rw [hbk]; rfl)
    have ok5 := pastS_ok P.ok nex0.th region ht P.th_args P.th_soft
    have hbo := P.bo_le
    have hre := P.re_le
    have eo : ∀ q ∈ entries (A 0) nex0.laz whole, q.o < s4.g.bo := fun q hq => (P.ent q hq).2.lt P.ok
    have U : ∀ x, x < s4.g.bo →
        HoonMap.get (unpM (pastS s4 nex0.th region).g) x = HoonMap.get (unpM s4.g) x := fun x hx => by
      rw [pastS_get, if_neg (by omega)]
    have T : ∀ x, x < s4.g.bo →
        HoonMap.get (pastS s4 nex0.th region).g.tags x = HoonMap.get s4.g.tags x := fun x hx => by
      rw [pastS_tags, if_neg (by omega)]
    have mem : ∀ q, q ∈ entries (A 0) (pastNex s4 nex0).laz whole ↔
        q = ⟨s4.g.bo, nex0.laz.sure, A 0, whole⟩ ∨ q ∈ entries (A 0) nex0.laz whole := fun q => by
      rw [entries_past]; exact List.mem_cons
    have no : HoonMap.get s4.sofp s4.g.bo = none := P.ok.sofp_none (Nat.le_refl _)
    have hnew : HoonMap.get (unpM (pastS s4 nex0.th region).g) s4.g.bo =
        some (renBlob (unproxy s4.g.cond) ⟨[], [], Termin.hop nex0.th⟩) := by rw [pastS_get, if_pos rfl]
    -- (G), (K), run 46: the new block has no op
    have hK5 : CelKeep s4 (pastS s4 nex0.th region) := fun o ho h => (h.emitS_old ho _).same rfl
    have hN5 : CelLab (pastS s4 nex0.th region) s4.g.bo :=
      (CelLab.emitS_new s4 (b := ⟨[], [], Termin.hop nex0.th⟩) opsCel_nil).same rfl
    have hPK5 : ParKeep s4 (pastS s4 nex0.th region) := fun o ho h => (h.emitS_old ho _).same rfl
    have hP5 : NoPar (pastS s4 nex0.th region) s4.g.bo :=
      (NoPar.emitS_new s4 (b := ⟨[], [], Termin.hop nex0.th⟩) rfl).same rfl
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
    · exact
        { ok := ok5
          shape := fun hS => BlkShape.same (s := emitS s4 ⟨[], [], Termin.hop nex0.th⟩)
            ((P.shape hS).emitHop P.ok.toLab [] P.th_args ht (par_nil_of_unp P.th_blk) P.celG.thC) rfl
          celKeep := P.celKeep.trans hK5 hbo
          parKeep := P.parKeep.trans hPK5 hbo
          celG := ⟨hN5, fun q hq => by
            rcases (mem q).1 hq with rfl | hq'
            · exact hN5
            · exact hK5 _ (eo q hq') (P.celG.entC q hq'), fun q hq => by
            rcases (mem q).1 hq with rfl | hq'
            · exact hP5
            · exact hPK5 _ (eo q hq') (P.celG.entP q hq')⟩
          entReg := fun q hq hlt r hr => by
            have hq' : q ∈ nex0.laz.ents := by
              rcases List.mem_cons.1 (show q ∈ _ :: nex0.laz.ents from hq) with rfl | h
              · exact absurd hlt (Nat.not_lt.2 hbo)
              · exact h
            exact P.entReg q hq' hlt r hr
          bo_le := by show sa.g.bo ≤ s4.g.bo + 1; omega
          re_le := hre
          frame := fun x hx hl h1 h2 => by rw [U x (by omega)]; exact P.frame x hx hl h1 h2
          th_lax := fun h _ => absurd h (Nat.not_lt.2 hbo)
          defs := fun x hx hn hd => NoDef.same (s := emitS s4 ⟨[], [], Termin.hop nex0.th⟩)
            ((P.defs x hx hn hd).emit _ (by simp [Opt.blockDefs])) rfl rfl rfl
          once := fun x hx => NoDef.same (s := emitS s4 ⟨[], [], Termin.hop nex0.th⟩)
            ((P.once x (by rw [lazyRegs_past] at hx; exact hx)).emit _ (by simp [Opt.blockDefs])) rfl rfl rfl
          jumps := fun t ht hn hj => NoJmp.same (s := emitS s4 ⟨[], [], Termin.hop nex0.th⟩)
            ((P.jumps t ht hn hj).emit _ (by
              simp [finTargets]
              intro h'
              rcases P.th_new with h2 | h2
              · omega
              · exact hn (h'.trans h2))) rfl rfl
          th_nojmp := fun _ => NoJmp.same (s := emitS s4 ⟨[], [], Termin.hop nex0.th⟩) (t := s4.g.bo)
            ((NoJmp.of_ge P.ok (Nat.le_refl _)).emit _ (fun hm => by
              have e : s4.g.bo = nex0.th.there := List.mem_singleton.1 hm
              omega)) rfl rfl
          names := (P.names).trans
            (Names.newBare P.ok (sb := pastS s4 nex0.th region) rfl rfl U
              (fun x b hx hb y hy => by
                rw [pastS_get] at hb
                split at hb
                · cases hb
                  simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, P.th_args] at hy
                · rw [P.ok.unpM_none hx] at hb; cases hb) (fun _ => False) (fun _ => False))
            hre hbo (fun _ _ h => h.elim) (fun _ _ h => h.elim)
          fam := fun hF => by
            obtain ⟨g4, f4⟩ := P.fam hF
            obtain ⟨h5, f5, _⟩ := g4.1.newBare P.ok (sb := pastS s4 nex0.th region) rfl rfl U
              (fun x b hx hb y hy => by
                rw [pastS_get] at hb
                split at hb
                · cases hb
                  simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, P.th_args] at hy
                · rw [P.ok.unpM_none hx] at hb; cases hb)
              (fun x b hx hb => by
                rw [pastS_get] at hb
                split at hb
                · cases hb; rfl
                · rw [P.ok.unpM_none hx] at hb; cases hb)
            have g5 : FamG (pastS s4 nex0.th region) nex0.laz :=
              FamG.fly f5 h5 g4.2 (fun x hx => (P.regs x hx).2) (fun e he => rfl)
            exact ⟨g5.toEntry no, f4.trans f5 hre⟩
          born := fun hs => (BornP.emit P.ok (P.born hs) ⟨[], [], Termin.hop nex0.th⟩ (fun t ht' => by
            simp [finTargets] at ht'; rw [ht']; exact ⟨ht, P.born hs⟩)).tail
            (s' := pastS s4 nex0.th region) rfl rfl
          chain := fun hs => (P.chain hs).then
            (EJ.tail (sb := emitS s4 ⟨[], [], Termin.hop nex0.th⟩) (EJ.emit P.ok ⟨[], [], Termin.hop nex0.th⟩
              (T := fun t => t = nex0.th.there) (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)) rfl rfl)
            P.ok ok5 P.bo_le rfl (fun t ht hn _ => by
              have e : t = nex0.th.there := ht
              subst e
              exact (P.own.th hn).lp)
          edges := fun hok => EJ.tail (sb := emitS s4 ⟨[], [], Termin.hop nex0.th⟩)
            ((P.edges hok).seq (th1 := nex0.th.there) (EJ.emit P.ok ⟨[], [], Termin.hop nex0.th⟩
              (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)) P.bo_le P.th_new
              (fun h => P.th_nojmp (NoJmp.of_elt hok h))) rfl rfl
          own := ⟨P.own.old.after rfl (BK.frameEq rfl (BFr.of_lt P.ok U) rfl), fun _ => (Own.of_ge P.ok (Nat.le_refl _)).same rfl, ⟨fun _ => (Own.of_ge P.ok (Nat.le_refl _)).same rfl, fun q hq => (by
            rcases (mem q).1 hq with rfl | h
            · exact (Own.of_ge P.ok (Nat.le_refl _)).same rfl
            · exact (P.own.g.ent q h).same rfl)⟩⟩
          soft_keys := P.soft_keys
          soft_old := P.soft_old
          req_old := P.req_old.trans (R2 := []) (ReqOld.of_eq (fun _ _ => rfl)) hbo hre (fun r hr => Or.inr hr)
            (fun r hr => by cases hr)
          sofp_old := P.sofp_old
          cond_old := P.cond_old
          keep := fun x b hb => by
            obtain ⟨b', hb', hp⟩ := P.keep x b hb
            exact ⟨b', by rw [U x (unpM_lt P.ok (by rw [hb']; rfl))]; exact hb', hp⟩
          vw := fun w hT hok' hG => P.toPostN0.vwThen hG (P.vw w hT hok' hG)
            (Total.VwN.pastHop P.ok P.th_args ht rfl rfl rfl rfl) rfl rfl rfl rfl rfl P.re_le
          front := fun x b hx hb hne => by
            obtain ⟨K, hK⟩ := P.front x b hx hb hne
            exact ⟨K, by rw [U x (unpM_lt P.ok (by rw [hK]; rfl))]; exact hK⟩
          th_args := rfl
          th_new := Or.inl hbo
          th_blk := ⟨_, hnew, rfl⟩
          ent := fun q hq => by
            rcases (mem q).1 hq with rfl | hq
            · exact ⟨Or.inl hbo, Or.inl ⟨by rw [hnew]; rfl, P.ok.soft_none (Nat.le_refl _)⟩⟩
            · obtain ⟨a, b⟩ := P.ent q hq
              refine ⟨a, ?_⟩
              rcases b with ⟨b1, b2⟩ | b
              · exact Or.inl ⟨by rw [U q.o (unpM_lt P.ok b1)]; exact b1, b2⟩
              · exact Or.inr b
          th_soft := P.ok.soft_none (Nat.le_refl _)
          regs := fun r hr => by rw [lazyRegs_past] at hr; exact P.regs r hr
          nodup := by rw [lazyRegs_past]; exact P.nodup
          ncond := fun r hr => by rw [lazyRegs_past] at hr; exact P.ncond r hr
          cond := P.cond
          tags := fun x hx => by rw [T x (by omega)]; exact P.tags x hx
          ent_tag := fun q hq t ht' => by
            rcases (mem q).1 hq with rfl | hq
            · rcases ht' with ht' | ⟨p, hp, _⟩
              · have ht2 : HoonMap.get (pastS s4 nex0.th region).g.tags s4.g.bo = some t := ht'
                rw [pastS_tags, if_pos rfl] at ht2
                exact Or.inl (by rw [← Option.some.inj ht2]; exact List.suffix_refl _)
              · have hp2 : HoonMap.get s4.sofp s4.g.bo = some p := hp
                rw [no] at hp2; cases hp2
            · have hlt := eo q hq
              refine P.ent_tag q hq t ?_
              rcases ht' with ht' | ⟨p, hp, ht'⟩
              · exact Or.inl (by rw [← T q.o hlt]; exact ht')
              · exact Or.inr ⟨p, hp, by rw [← T p.o (P.ok.lab_lt hp)]; exact ht'⟩
          blk := fun x hx hb => by
            obtain ⟨q, hq, p, hp, hb⟩ := hb
            rcases (mem q).1 hq with rfl | hq
            · have hp2 : HoonMap.get s4.sofp s4.g.bo = some p := hp
              rw [no] at hp2; cases hp2
            · exact P.blk x hx ⟨q, hq, p, hp, hb⟩
          lax := by
            have := P.lax
            simpa [laxOK, pastNex, laxIn, Sure.bunt] using this
          norm := ⟨trivial, fun q hq => by
            rcases (mem q).1 hq with rfl | hq
            · exact P.norm.1
            · exact P.norm.2 q hq⟩
          normB := ⟨trivial, fun e he => by
            have he' : e ∈ (⟨s4.g.bo, [], nex0.laz.sure⟩ :: nex0.laz.ents : List (LazyEnt LS)) := he
            rcases List.mem_cons.1 he' with rfl | he'
            · exact P.normB.1
            · exact P.normB.2 e he'⟩
          keys := by
            show ((entries (A 0) (pastNex s4 nex0).laz whole).map (·.o)).Nodup
            rw [entries_past, List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, P.keys⟩
            obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
            have := eo q hq
            have e' : q.o = s4.g.bo := e
            omega
          lab_new := fun q hq p hp => by
            rcases (mem q).1 hq with rfl | hq
            · have hp2 : HoonMap.get s4.sofp s4.g.bo = some p := hp
              rw [no] at hp2; cases hp2
            · exact P.lab_new q hq p hp }
    · intro σ w subj rs fuel f hW hN hRA hLA hO hF hrd hsome
      obtain ⟨f', H⟩ := R w subj rs fuel f hW hN hRA hLA hO hF hrd hsome
      refine ⟨f', ?_⟩
      have bR := hN.ridersE_lt hoka
      have rR := hN.sure_lt
      have key := RunNexS_past (gul := gul) P.ok nex0 region P.th_args hbk hpar w subj f rs eo
        (fun q hq => by have := bR q hq; omega) (fun q hq => by have := (hW.frames q hq).1; omega)
        (List.pairwise_cons.1 hRA).2
        (fun r hr x hx hx' => by
          have a := rR r hr x hx
          rcases (P.regs x hx').1 with b | b
          · omega
          · exact (List.pairwise_cons.1 hRA).1 r hr x b (mem_lazyRegs.2 (Or.inl hx)))
      have e : eqRUNSA ans gul w code fuel sa (pastS s4 nex0.th region) nm (CGoalL.next laz th) (pastNex s4 nex0) subj f f'
          rs = eqRUNSA ans gul w code fuel sa s4 nm (CGoalL.next laz th) nex0 subj f f' rs := by
        unfold eqRUNSA
        rw [show (pastNex s4 nex0).th.there = s4.g.bo from rfl, key]
      rw [e]; exact H
    · intro q hq
      rcases (mem q).1 hq with rfl | hq
      · exact hE.blk _ _ no
      · exact hE.mono s4 _ q (g q hq) rfl (fun _ _ => rfl)
    · unfold rides crashFree
      simp only [pastNex, Sure.bunt, Bool.true_and, Bool.or_eq_true]
      left
      rw [List.all_eq_true]
      intro a ha
      exact absurd ha (HoonSet.mem_empty a)

end Formalization.SkaModel.RunSpec
