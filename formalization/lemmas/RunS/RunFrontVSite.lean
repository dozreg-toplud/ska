import lemmas.RunS.RunVwGate
import lemmas.RunS.RunVwLeaf
import lemmas.RunS.RunVwHint
import lemmas.RunS.RunVwSix
import lemmas.RunS.RunKernSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The view of a gate at its sites (track W, run three, 2026-12-23)

The consumer `VwG.ofFront` of track V (`RunVwGate.lean`) asks, beside (READ) / (COVER) (`FrontV`) and (DEFS-AT)
(`FrontAt`), fifteen facts of the two states.  This file supplies them from what a gate of `RunFrontV.lean`
leaves (`FrontW`, `FrontK`) and from `StOK` of the state before the gate, so that a site states only what is its
own.

1. From `StOK`: `hu` (the old registers keep their proxies, `FrontW.hu`), `hargs` (`hargs_ok`), and the bound of
   the definitions of a view (`viewE_defs_lt` of `RunVwSix.lean`; the jump lemma is `jmpArg_fin` of
   `RunVwHint.lean`).
2. `FrontW.hhome`: the home of an entry in flight is kept, when a soft label keeps its part or is retired and is
   a label of an entry of the need.
3. `noReach_fresh`: no block of a view reaches a label that no block jumps to.
4. **`VwG.ofFrontW`**: the three clauses of a gate that hands back registers at or above `re-gen` at a label that
   nothing jumps to.
5. **`kerf_vw`**: the view of `+kerf` from the state before it (`KerfPostS`): the hop block (`VwN.hopKeep`),
   then the walk of `+kern`.  **`kerf_then_vw`**: with the view of the case toward the one register behind it
   (the sites `kerf_thenS` of `RunSixSoft.lean` and `kerf_then_rew` of `RunCallN.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

/-! ## 1. From `StOK` -/

/-- A jump of a block of a well formed state, read through the proxies, passes registers below `re-gen`. -/
theorem hargs_ok {s : GenSf TM} (hok : StOK s) : ∀ k b, HoonMap.get s.g.blocks k = some b →
    ∀ j ∈ getJmps (renFin (unproxy s.g.cond) b.fin), ∀ r, some r ∈ j.args → r < s.g.re := by
  intro k b hb j hj r hr
  rw [getJmps_ren] at hj
  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
  have hr' : some r ∈ j0.args.map (Option.map (unproxy s.g.cond)) := hr
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hr'
  cases a with
  | none => cases e
  | some r0 =>
    have e' : unproxy s.g.cond r0 = r := Option.some.inj e
    rw [← e']
    exact unproxy_lt hok (hok.uses k b hb r0 (List.mem_append_right _ (jmpArg_fin hj0 ha)))

/-- **`hu` of the consumer**: a register of an old block (a parameter, a register of an op or of a request op, a
register of the terminator) is below `re-gen`, so the gate keeps its proxy. -/
theorem FrontW.hu {S : Nat → Prop} {C D : Nat → Nat → Prop} {s s' : GenSf TM} (h : FrontW S C D s s')
    (hok : StOK s) : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x := by
  intro k b hb
  refine ⟨fun x hx => h.old (hok.defs k b hb x (List.mem_append_left _ hx)), fun p hp x hx => ?_,
    fun x hx => h.old (hok.uses k b hb x (List.mem_append_right _ hx))⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact h.old (hok.uses k b hb x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hx⟩)))
  · rw [reqOps_eq] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c, e, y, hc, _, hy, rfl⟩ := mem_vwCels.1 hp
      have hx' : x = y.1 := by simpa [Opt.poleRegs] using hx
      rw [hx']; exact h.old (hok.soft.req c e hc y hy).1
    · obtain ⟨c, e, y, z, hc, _, hy, hz, rfl⟩ := mem_vwFills.1 hp
      have hx' : x = z := by simpa [Opt.poleRegs] using hx
      rw [hx']; exact h.old ((hok.soft.req c e hc y hy).2 z hz)

/-! ## 2. The home of an entry in flight -/

/-- **`hhome` of the consumer**: a soft label keeps its part, or is retired and is a label of an entry of the
need (`+soft-end`); a call keeps its head (`FrontV.req`), no call is new.  An entry in flight is at no soft label
of an entry of the need (`FlightApart`), so its home is kept. -/
theorem FrontW.hhome {S : Nat → Prop} {C D : Nat → Nat → Prop} {s s' : GenSf TM} (h : FrontW S C D s s')
    {ents : List (LazyEnt LS)}
    (hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l)) :
    ∀ F, FlightOK s F → FlightApart s ⟨Sure.bunt, ents⟩ F → ∀ e ∈ F, softHome s' e.o = softHome s e.o := by
  intro F _ hA e he
  have key : ∀ p, (HoonMap.get s'.soft p).map (·.head) = (HoonMap.get s.soft p).map (·.head) := by
    intro p
    cases hc : HoonMap.get s.soft p with
    | none => rw [h.soft_new p hc]
    | some c =>
      obtain ⟨R, hR, _⟩ := h.fv.req p c hc
      rw [hR]; rfl
  unfold softHome
  rcases hsp e.o with h1 | ⟨h1, q, hq, hqo⟩
  · rw [h1]
    cases HoonMap.get s.sofp e.o with
    | none => rfl
    | some p => exact key p.o
  · rw [h1]
    cases h0 : HoonMap.get s.sofp e.o with
    | none => rfl
    | some p => exact absurd hqo.symm (hA q hq (by rw [hqo, h0]; rfl) e he)

/-! ## 3. A label that nothing jumps to -/

/-- No block of a view reaches a label that no block of the state jumps to, but the label itself. -/
theorem noReach_fresh {s : GenSf TM} {E : List (LazyEnt LS)} {c o : Nat} (hco : c ≠ o)
    (hnj : ∀ k b, HoonMap.get s.g.blocks k = some b → o ∉ finTargets b.fin) : ¬ GFrom (viewE E s) c o := by
  intro hg
  have key : ∀ x z, GFrom (viewE E s) x z → z = o → x = o := by
    intro x z hg
    induction hg with
    | refl x => exact id
    | @step x z b j hb hj _ ih =>
      intro e
      have hj' : j.there = o := ih e
      exfalso
      by_cases h0 : x = 0
      · rw [h0, viewE_zero] at hb; cases hb
      · rw [viewE_ne E s h0] at hb
        cases hraw : HoonMap.get s.g.blocks x with
        | none => rw [hraw] at hb; cases hb
        | some b0 =>
          rw [hraw] at hb
          simp only [Option.map_some, Option.some.injEq] at hb
          subst hb
          have ht : j.there ∈ finTargets b0.fin := renFin_tgt hj
          rw [hj'] at ht
          exact hnj x b0 hraw ht
  exact hco (key c o hg rfl)

/-! ## 4. The consumer, from `FrontW` and `FrontK` -/

/-- **The three clauses of a gate** (`VwG`), from what the gate leaves (`FrontW`, `FrontK`) and `StOK` of the
state before it: the gate meets the entries `ents` and the sure registers `gs` at `o` out of the registers `sr`,
which are at or above `re-gen` of the state before; nothing jumps to `o`, and `o` is no block of a bond. -/
theorem VwG.ofFrontW {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat}
    (fw : FrontW (· ∈ sr) (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (FrDs s.sofp ents) s s')
    (fk : FrontK sr s s') (hok : StOK s)
    (hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l))
    (hnew : ∀ r ∈ sr, s.g.re ≤ r)
    (hE : ∀ e ∈ ents, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hso : HoonMap.get s.soft o = none)
    (hnj : ∀ k b, HoonMap.get s.g.blocks k = some b → o ∉ finTargets b.fin) :
    VwG s s' ents o gs [] o sr :=
  VwG.ofFront fw.toV fw.toAt fw.hsn (fw.hu hok) fw.hnpK fw.hnpR
    (fun k b hb => by
      cases hp : HoonMap.get s.sofp k with
      | none => rfl
      | some p => rw [(hok.soft.lab k p hp).2] at hb; cases hb)
    fk.nd fk.ndR (fw.hhome hsp) (hargs_ok hok) (fun r hr => Or.inl (hnew r hr))
    (fun c e y hc hy => fw.old (hok.soft.req c e hc y hy).1)
    (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
    (fun F _ c e y hc _ _ _ => noReach_fresh (fun h => by rw [h, hso] at hc; cases hc) hnj)
    (fun F _ hFr r hr c _ hd => by
      obtain ⟨z, bz, _, hz, hd⟩ := hd
      have h1 := viewE_defs_lt hok (ents := ents ++ F)
        (fun e he => (List.mem_append.1 he).elim (hE e) (fun h ρ hρ => (hFr e h ρ hρ).1)) hz hd
      have h2 := hnew r hr
      omega)
    (fun F _ c e R y hc hc' hy hns => absurd (fk.src c e R hc hc' y hy) hns)
    -- the new half of `src` (track V, 2026-12-23): the gate puts no block and keeps the ends, so no block jumps
    -- to `o` behind it either, and `o` is no block of a bond
    (fun F X _ _ _ => SrcNS.of_noJmp (fun y b0 hb0 => by
        cases hr : HoonMap.get s.g.blocks y with
        | none => rw [fw.fv.new y hr] at hb0; cases hb0
        | some b1 =>
          obtain ⟨K, hK, _⟩ := fw.fv.blk y b1 hr
          rw [hK] at hb0
          cases hb0
          exact hnj y b1 hr) (fw.soft_new o hso) _)
    (fw.reqNP hok)

/-! ## 4b. A site that puts nothing: a need that asks nothing, met by a new register -/

/-- **A need that asks nothing, met by a register at or above `re-gen`, at the goal's target** (`none_stepN` of
`RunOpsNext.lean`: `+collapse-lazy-atom` handed back `~`): the step puts nothing, so the view is the same; the
entries name no register (`VwN.unsure`), the sure part names none, and the register handed back is passed by no
jump of the view (`VwG.fresh`, `viewE_args_lt` of `RunVwHint.lean`). -/
theorem VwN.noneReg {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {x : Nat} (hok : StOK s)
    (hn : noneEquivalentL laz = true) (hbl : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond)
    (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) (hx : s.g.re ≤ x) :
    VwN s s' laz th ⟨ofSure ⟨Need.this x, HoonSet.empty⟩, jmp0 th.there⟩ := by
  have hs : flattenNeed laz.sure.ned = [] := by
    have hn' := hn
    unfold noneEquivalentL at hn'
    simp only [Bool.and_eq_true, List.all_eq_true] at hn'
    have h := hn'.1
    unfold sureEmpty at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]
    rfl
  have h0 : VwG s s' [] th.there (flattenNeed laz.sure.ned) [] th.there (flattenNeed laz.sure.ned ++ [x]) :=
    VwG.fresh hbl hc hso hsp (fun ents y b j hb hj r hr hm => by
      have h1 := viewE_args_lt hok hb hj hr
      have h2 : r = x := List.mem_singleton.1 hm
      omega)
      (fun F o c hc q hq _ hm => by
        have h1 := unproxy_lt hok (hok.soft.req o c hc q hq).1
        have h2 : unproxy s.g.cond q.1 = x := List.mem_singleton.1 hm
        omega)
  have e : flattenNeed laz.sure.ned ++ [x] = [x] := by rw [hs]; rfl
  rw [e] at h0
  exact VwN.unsure (noneEq_noFill hn) (VwG.toN h0)

/-! ## 4c. The hop block of `+past`: the sure need becomes the entry of the new block -/

/-- **The view behind the hop block of `+past`, the sure need as the entry of the new block, is the view before
with one block on top** (the one-block form of `forkMid_onTop` of `RunVwSix.lean`). -/
theorem pastHop_onTop {s : GenSf TM} {E F : List (LazyEnt LS)} {th : Jmp} (sur : Sure LS) (hok : StOK s)
    (ha : th.args = []) (ht : th.there < s.g.bo) :
    OnTop (viewE (E ++ F) s) (viewE (⟨s.g.bo, [], sur⟩ :: (E ++ F)) (emitS s (hopB th))) s.g.bo := by
  have hsn : softHome s s.g.bo = none := softHome_none_of (sofp_none_of_ge hok (Nat.le_refl _))
  refine ⟨fun k b' hk hb' => ?_, fun k b j hb hj => ?_, fun k b' hk hb' j hj => ?_⟩
  · rw [viewE_emitS_old _ s (hopB th) (Nat.ne_of_lt hk)] at hb'
    refine viewE_simAt (fun x hx => ?_) (fun x hx => ?_) hb'
    · obtain ⟨e', he', h1, h2, h3⟩ := mem_entOwnL.1 hx
      rcases List.mem_cons.1 he' with h | h
      · rw [h] at h2
        have h2' : s.g.bo = k := h2
        omega
      · exact mem_entOwnL.2 ⟨e', h, h1, h2, h3⟩
    · obtain ⟨e', he', h1, h3⟩ := mem_entSoftL.1 hx
      rcases List.mem_cons.1 he' with h | h
      · rw [h] at h1
        have h1' : softHome s s.g.bo = some k := h1
        rw [hsn] at h1'; cases h1'
      · exact mem_entSoftL.2 ⟨e', h, h1, h3⟩
  · obtain ⟨br, hbr, hjj⟩ := viewE_viewOf _ s hb
    exact (hok.lab _ _ hbr).2 _ (hjj j hj)
  · have hraw : ∀ b0, HoonMap.get (emitS s (hopB th)).g.blocks k = some b0 → b0 = hopB th := by
      intro b0 h
      have h' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo (hopB th)) k = some b0 := h
      rw [HoonMap.get_put] at h'
      by_cases h2 : k = s.g.bo
      · rw [if_pos h2] at h'; exact (Option.some.inj h').symm
      · rw [if_neg h2] at h'
        exact absurd (hok.lab k b0 h').1 (Nat.not_lt.2 hk)
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨b0, hb0, hm⟩ := viewE_args_raw hb' hj hr
      rw [finRegs_renFin] at hm
      rw [hraw b0 hb0] at hm
      simp [finRegs, Opt.jmpRegs, ha] at hm
    · obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ _ hb'
      have hm := hjj j hj
      rw [hraw b0 hb0] at hm
      have e' : j.there = th.there := by simpa [hopB, finTargets] using hm
      omega

/-- **The hop block of `+past` between two sides**: the side before is the target `th` with the sure registers of
`sur` and the entries `E`; the side behind is the new block with no sure register and the entry `[bo-gen sur]` in
front of `E`.  (LIVE): what is live at the new block is filled by none of the registers of `sur` (they are the
fills of the new entry) and was live at `th` (`Live.topHop`).  (ARG): the new block passes nothing and nothing
jumps to it (`OnTop`).  (SRC): no old block defines more, and the new entry is at no soft label. -/
theorem VwG.pastHop {s : GenSf TM} {E : List (LazyEnt LS)} {th : Jmp} (sur : Sure LS) (hok : StOK s)
    (ha : th.args = []) (ht : th.there < s.g.bo) :
    VwG s (emitS s (hopB th)) E th.there (flattenNeed sur.ned) (⟨s.g.bo, [], sur⟩ :: E) s.g.bo [] := by
  have hn0 : s.g.bo ≠ 0 := by omega
  have hsn' : softHome (emitS s (hopB th)) s.g.bo = none :=
    softHome_none_of (s := emitS s (hopB th)) (sofp_none_of_ge hok (Nat.le_refl _))
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F X hF hA hFr hX h0 => ?_⟩
  · intro h' hh' r hr
    rw [List.mem_singleton.1 hh'] at hr
    have hr' : Live (viewE (⟨s.g.bo, [], sur⟩ :: (E ++ F)) (emitS s (hopB th))) s.g.bo r := hr
    obtain ⟨hn, h2⟩ := Live.topHop (ents := ⟨s.g.bo, [], sur⟩ :: (E ++ F)) (s := s) (j := th)
      (g := flattenNeed sur.ned) hn0 (reqOps_nil (fun o c hc => Nat.ne_of_lt (hok.head_lt hc))) ha
      (fun x hx => mem_entOwnL.2 ⟨⟨s.g.bo, [], sur⟩, List.mem_cons_self, hsn', rfl, hx⟩) hr'
    have h3 := (Live.emitS_old (s := s) (b := hopB th) hok.lab ht).1 h2
    have h4 : Live (viewE (E ++ F) s) th.there r :=
      Live.viewE_ents rfl rfl rfl
        (fun k x hx => by
          obtain ⟨e, he, a1, a2, a3⟩ := mem_entOwnL.1 hx
          exact mem_entOwnL.2 ⟨e, List.mem_cons_of_mem _ he, a1, a2, a3⟩)
        (fun k x hx => by
          obtain ⟨e, he, a1, a3⟩ := mem_entSoftL.1 hx
          exact Or.inr (mem_entSoftL.2 ⟨e, List.mem_cons_of_mem _ he, a1, a3⟩)) h3
    exact Or.inr ⟨hn, th.there, List.mem_singleton.2 rfl, h4⟩
  · have OT := pastHop_onTop (E := E) (F := F) sur hok ha ht
    exact ⟨OT.argND hND, OT.argNS (Nat.le_refl _) _⟩
  · have OT := pastHop_onTop (E := E) (F := F) sur hok ha ht
    have a : SrcAp (E ++ F) (emitS s (hopB th)) := SrcAp.eq rfl rfl rfl h0.1.2
    refine ⟨⟨fun o c hc q hq hd => h0.1.1 o c hc q hq (OT.defB hd (hok.key_lt hc)), ?_⟩,
      fun o c hc q hq hg _ => absurd (OT.gFrom hg (hok.key_lt hc)).2 (Nat.lt_irrefl _),
      fun e he p hp hg => ?_⟩
    · refine ⟨?_, a.2⟩
      intro o c hc q hq e he hh
      rcases List.mem_cons.1 he with h | h
      · rw [h] at hh
        have hh' : softHome (emitS s (hopB th)) s.g.bo = some c.head := hh
        rw [hsn'] at hh'; cases hh'
      · exact a.1 o c hc q hq e h hh
    · have hp' : HoonMap.get s.sofp e.o = some p := hp
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok.sofp _ p hp')
      exact absurd (OT.gFrom hg (hok.key_lt hc0)).2 (Nat.lt_irrefl _)

/-- **The hop block of `+past` as the clauses of a call** toward `[laz th]`, in a state `s'` whose blocks,
proxies, calls and soft labels are those behind the hop block (`pastS` of `RunPast.lean` adds a tag): the need
handed back is `pastNex`. -/
theorem VwN.pastHop {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (hok : StOK s) (ha : th.args = [])
    (ht : th.there < s.g.bo) (hbl : s'.g.blocks = (emitS s (hopB th)).g.blocks)
    (hc : s'.g.cond = (emitS s (hopB th)).g.cond) (hso : s'.soft = (emitS s (hopB th)).soft)
    (hsp : s'.sofp = (emitS s (hopB th)).sofp) :
    VwN s s' laz th ⟨⟨Sure.bunt, ⟨s.g.bo, [], laz.sure⟩ :: laz.ents⟩, jmp0 s.g.bo⟩ := by
  have h := VwG.pastHop (E := laz.ents) laz.sure hok ha ht
  have hV : ∀ ents, viewE ents s' = viewE ents (emitS s (hopB th)) := fun ents => viewE_eq hbl hc hso hsp
  refine VwG.toN ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F X hF hA hFr hX h0 => ?_⟩
  · have b := h.live F hF hA
    show LiveRel _ (viewE _ s') _ _ _ _
    rw [hV]
    exact b
  · have b := h.arg F X hF hA hFr hX hND hNS
    show ArgND (viewE _ s') ∧ ArgNS (viewE _ s') _ _
    rw [hV]
    exact b
  · exact SrcSide.eq hbl hc hso hsp (h.src F X hF hA hFr hX h0)

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-! ## 5. The view of `+kerf` -/

/-- **The view of `+kerf`** (Hoon line 5088), from the state before it: the hop block in front of the goal's
target keeps the goal's side (`VwN.hopKeep`), then the walk of `+kern` meets the need out of the one register
`r` at the hop block (`VwG.ofFrontW` on the fields `fw`, `fk` of `KerfPostS`). -/
theorem kerf_vw {s s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (KF : KerfPostS (gul := gul) s s1 laz th o r) (hok : StOK s) (hG : GoalN s laz th) :
    Total.VwN s s1 laz th ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ := by
  have ho : o = s.g.bo := KF.o_eq
  have hr : r = s.g.re := KF.r_eq
  subst ho
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have hmem : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  have hElt : ∀ e ∈ laz.ents, e.o < s.g.bo := fun e he => EntAt.lt hok (hG.ent _ (hmem e he))
  -- the hop block
  have h1 : Total.VwN s (hopS s th) laz th ⟨laz, jmp0 s.g.bo⟩ :=
    Total.VwN.hopKeep (s1 := s) (s0 := s) rfl rfl rfl rfl rfl hok hG.th_args ht hElt rfl (fun _ h => h)
  -- the walk
  have hG2 : Total.VwG (hopS s th) s1 laz.ents s.g.bo (flattenNeed laz.sure.ned) [] s.g.bo [r] := by
    refine Total.VwG.ofFrontW KF.fw KF.fk hok1 (fun l => ?_) (fun x hx => ?_) (fun e he ρ hρ => ?_)
      (hok.soft_none (Nat.le_refl _)) (fun k b hb => ?_)
    · rw [KF.sofp l]
      by_cases hl : l ∈ (entries (A 0) laz whole).map (·.o)
      · rw [if_pos hl]
        obtain ⟨q, hq, hqo⟩ := List.mem_map.1 hl
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact Or.inr ⟨rfl, e, he, hqo⟩
      · rw [if_neg hl]; exact Or.inl rfl
    · rw [List.mem_singleton.1 hx, hr]; exact Nat.le_refl _
    · exact hG.regs ρ (frCL_regs (o := s.g.bo) (x := e.o) (Or.inr ⟨e, he, rfl, hρ⟩))
    · have hb' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop th⟩) k = some b := hb
      rw [HoonMap.get_put] at hb'
      by_cases hk : k = s.g.bo
      · rw [if_pos hk] at hb'
        cases hb'
        intro hm
        simp [finTargets] at hm
        omega
      · rw [if_neg hk] at hb'
        intro hm
        have := (hok.lab k b hb').2 _ hm
        omega
  have h2 : Total.VwN (hopS s th) s1 laz (jmp0 s.g.bo) ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 s.g.bo⟩ :=
    Total.VwN.ofFront (sr0 := ⟨Need.this r, HoonSet.empty⟩) hG2
  exact Total.VwN.then (s1' := hopS s th) (nq := ⟨laz, jmp0 s.g.bo⟩) h1 h2 rfl rfl rfl rfl (Nat.le_succ _)
    (Nat.le_refl _) (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun _ _ h => h) (fun _ h => Or.inr h)

/-- **The goal toward the one register of `+kerf`, at the state after it** (the first half of `kerf_mid` of
`RunSixSoft.lean`, which is above this file). -/
theorem kerf_goalN {s0 s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (hok0 : StOK s0) (KF : KerfPostS (gul := gul) s0 s1 laz th o r) :
    GoalN s1 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) := by
  have hreg : ∀ {x : Nat}, x ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) → x = r := fun h => by
    rw [lazyRegs_ofSure] at h; simpa [flattenNeed] using h
  refine ⟨rfl, KF.blk, ?_, fun x hx => (by cases hx), fun x hx => ?_, ?_, fun x hx => ?_,
    fun x hx => by rw [hreg hx]; exact KF.nodef, OwnG.ofSure _ KF.own_o, CelG.ofSure _ KF.cel_o⟩
  · show HoonMap.get s1.soft o = none
    rw [KF.o_eq]
    exact KF.soft_keys _ (hok0.soft_none (Nat.le_refl _))
  · rw [hreg hx, KF.r_eq]; exact KF.re_lt
  · rw [lazyRegs_ofSure]; simp [flattenNeed]
  · rw [hreg hx]; exact KF.ncond

/-- **`+kerf`, then a case toward its one register: the view**, from a base state `sa` with the view of the state
`s` before `+kerf` and `re-gen` not above it (`s` is `sa`, or `sa` with `re-gen` set forward over registers that
were made), toward a state `s1'` with the view of the state after `+kerf` (that state, or it with `re-gen` set
back). -/
theorem kerf_then_vw {sa s s1 s1' s7 : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat} {nex : NextL LS}
    (KF : KerfPostS (gul := gul) s s1 laz th o r) (hok : StOK s) (hG : GoalN s laz th)
    (h2 : Total.VwN s1' s7 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) nex)
    (hbl0 : s.g.blocks = sa.g.blocks) (hc0 : s.g.cond = sa.g.cond) (hso0 : s.soft = sa.soft)
    (hsp0 : s.sofp = sa.sofp) (hbo0 : s.g.bo = sa.g.bo) (hre0 : sa.g.re ≤ s.g.re)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : sa.g.bo ≤ s1'.g.bo) (hre : sa.g.re ≤ s1'.g.re) :
    Total.VwN sa s7 laz th nex := by
  have hreg : ∀ {x : Nat}, x ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) → x = r := fun h => by
    rw [lazyRegs_ofSure] at h; simpa [flattenNeed] using h
  refine Total.VwN.then (nq := ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩)
    (Total.VwN.rewBase (kerf_vw KF hok hG) hbl0 hc0 hso0 hsp0 hbo0 hre0) h2 hbl hc hso hsp hbo hre
    (fun q hq => by cases hq) (fun l _ h => ?_) (fun x hx => Or.inl ?_)
  · rw [KF.sofp l] at h
    rw [← hsp0]
    split at h
    · cases h
    · exact h
  · rw [hreg hx, KF.r_eq]; exact hre0

/-! ## 6. The view of `+mede` at a need with no entry at a soft label -/

/-- **The view of `+mede`** (Hoon line 6054) at a need with no entry at a soft label, from the state before it:
the hop block in front of the goal's target keeps the goal's side (`VwN.hopKeep`), then the walk of the gate of
`+mede` meets the need at the hop block out of no register (`VwG.ofFrontW` at `sr := []` on `medeWalk_fw`; no
record is filed, so `FrontK` is free). -/
theorem mede_vw {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {k : Noun} {gb : Gen TM}
    (hw : walkLazy (medeGate k) s.g.bo laz (hopS s th).g = some ((), gb)) (hok : StOK s)
    (hG : GoalN s laz th) (hns : NoSoftEnt s laz) :
    Total.VwN s ⟨gb, s.soft, s.sofp⟩ laz th ⟨ofSure Sure.bunt, jmp0 s.g.bo⟩ := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have hmem : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  have hElt : ∀ e ∈ laz.ents, e.o < s.g.bo := fun e he => EntAt.lt hok (hG.ent _ (hmem e he))
  -- the hop block
  have h1 : Total.VwN s (hopS s th) laz th ⟨laz, jmp0 s.g.bo⟩ :=
    Total.VwN.hopKeep (s1 := s) (s0 := s) rfl rfl rfl rfl rfl hok hG.th_args ht hElt rfl (fun _ h => h)
  -- the walk
  have hregs : regsOf (about k s.g.bo laz whole) = lazyRegs laz := regsOf_about k _ laz whole
  have fw0 : Total.FrontW (fun _ => False) (Total.FrCL s.g.bo laz) (fun _ _ => False) (hopS s th)
      ⟨gb, s.soft, s.sofp⟩ :=
    Total.medeWalk_fw s.g.re k s.g.bo laz (hopS s th).g gb s.soft s.sofp hw
      ⟨hok1.nodrop, Nat.le_refl _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have fw : Total.FrontW (· ∈ ([] : List Nat)) (Total.FrCL s.g.bo laz) (Total.FrDs (hopS s th).sofp laz.ents)
      (hopS s th) ⟨gb, s.soft, s.sofp⟩ :=
    (fw0.monoS (fun _ h => h.elim)).congr (fun _ _ => Iff.rfl)
      (fun c ρ => ⟨fun ⟨e, he, p, hp, _⟩ => (by
        have hp' : HoonMap.get s.sofp e.o = some p := hp
        rw [hns e he] at hp'; cases hp'), False.elim⟩)
  have fk : Total.FrontK [] (hopS s th) ⟨gb, s.soft, s.sofp⟩ :=
    Total.FrontK.ofAt fw.fa (Total.FrontSrc.same _ rfl) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h)
  have hG2 : Total.VwG (hopS s th) ⟨gb, s.soft, s.sofp⟩ laz.ents s.g.bo (flattenNeed laz.sure.ned) [] s.g.bo
      [] := by
    refine Total.VwG.ofFrontW fw fk hok1 (fun l => Or.inl rfl) (fun x hx => by cases hx)
      (fun e he ρ hρ => ?_) (hok.soft_none (Nat.le_refl _)) (fun k b hb => ?_)
    · exact hG.regs ρ (frCL_regs (o := s.g.bo) (x := e.o) (Or.inr ⟨e, he, rfl, hρ⟩))
    · have hb' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop th⟩) k = some b := hb
      rw [HoonMap.get_put] at hb'
      by_cases hk : k = s.g.bo
      · rw [if_pos hk] at hb'
        cases hb'
        intro hm
        simp [finTargets] at hm
        omega
      · rw [if_neg hk] at hb'
        intro hm
        have := (hok.lab k b hb').2 _ hm
        omega
  have h2 : Total.VwN (hopS s th) ⟨gb, s.soft, s.sofp⟩ laz (jmp0 s.g.bo) ⟨ofSure Sure.bunt, jmp0 s.g.bo⟩ :=
    Total.VwN.ofFront (sr0 := Sure.bunt) hG2
  exact Total.VwN.then (s1' := hopS s th) (nq := ⟨laz, jmp0 s.g.bo⟩) h1 h2 rfl rfl rfl rfl (Nat.le_succ _)
    (Nat.le_refl _) (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun _ _ h => h) (fun _ h => Or.inr h)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.VwG.ofFrontW
#print axioms Formalization.SkaModel.Total.VwN.noneReg
#print axioms Formalization.SkaModel.Total.VwN.pastHop
#print axioms Formalization.SkaModel.RunSpec.kerf_vw
#print axioms Formalization.SkaModel.RunSpec.kerf_then_vw
#print axioms Formalization.SkaModel.RunSpec.mede_vw
