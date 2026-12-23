import lemmas.RunS.RunVwGate
import lemmas.RunS.RunVwLeaf
import lemmas.RunS.RunVwHint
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
   the definitions of a view (`viewE_defs_lt`).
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

/-- A register that a jump of a terminator passes is a register of the terminator. -/
theorem jmpArg_finRegs {fin : Termin} {j : Jmp} {r : Nat} (hj : j ∈ getJmps fin) (hr : some r ∈ j.args) :
    r ∈ finRegs fin := by
  have hjr : r ∈ Opt.jmpRegs j := List.mem_filterMap.2 ⟨some r, hr, rfl⟩
  cases fin with
  | clq s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hjr]
  | eqq l q z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hjr]
  | brn s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hjr]
  | brz s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hjr]
  | lti n s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hjr]
  | hop t => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; simpa [finRegs] using hjr
  | jmp a v => simp [getJmps] at hj
  | jmf a v n => simp [getJmps] at hj
  | jsp a s => simp [getJmps] at hj
  | _ => simp [getJmps] at hj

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
    exact unproxy_lt hok (hok.uses k b hb r0 (List.mem_append_right _ (jmpArg_finRegs hj0 ha)))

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

/-- **What a view defines is below `re-gen`**, when the registers of its entries are. -/
theorem viewE_defs_lt {s : GenSf TM} (hok : StOK s) {E : List (LazyEnt LS)}
    (hE : ∀ e ∈ E, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) {k : Nat} {b : Blob}
    (hb : viewE E s k = some b) : ∀ r ∈ blockDefs b, r < s.g.re := by
  intro r hr
  by_cases h0 : k = 0
  · rw [h0, viewE_zero] at hb; cases hb
  · rw [viewE_ne E s h0] at hb
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hb; cases hb
    | some b0 =>
      rw [hraw] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      rcases mem_defs_view.1 hr with h | h | h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact unproxy_lt hok (hok.defs k b0 hraw x (List.mem_append_left _ hx))
      · obtain ⟨e, he, _, _, hx⟩ := mem_entOwnL.1 h
        exact hE e he r hx
      · obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 h
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        rw [aliasDst_renV] at hpd
        cases hd0 : aliasDst p0 with
        | none => rw [hd0] at hpd; cases hpd
        | some d0 =>
          rw [hd0] at hpd
          have e : unproxy s.g.cond d0 = r := Option.some.inj hpd
          rw [← e]
          refine unproxy_lt hok ?_
          rcases List.mem_append.1 hp0 with hp0 | hp0
          · exact hok.defs k b0 hraw d0
              (List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨p0, hp0, hd0⟩)))
          · rw [reqOps_eq] at hp0
            rcases List.mem_append.1 hp0 with hp0 | hp0
            · obtain ⟨c, e, y, hc, _, hy, rfl⟩ := mem_vwCels.1 hp0
              cases hd0
            · obtain ⟨c, e, y, z, hc, _, hy, hz, rfl⟩ := mem_vwFills.1 hp0
              have ez : z = d0 := Option.some.inj hd0
              rw [← ez]
              exact (hok.soft.req c e hc y hy).2 z hz
      · obtain ⟨e, he, _, hx⟩ := mem_entSoftL.1 h
        exact hE e he r hx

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
      have h1 := viewE_defs_lt hok (E := ents ++ F)
        (fun e he => (List.mem_append.1 he).elim (hE e) (fun h ρ hρ => (hFr e h ρ hρ).1)) hz r hd
      have h2 := hnew r hr
      omega)
    (fun F _ c e R y hc hc' hy hns => absurd (fk.src c e R hc hc' y hy) hns)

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
  have e : flattenNeed laz.sure.ned ++ [x] = [x] := by rw [hs]; rfl
  rw [e] at h0
  exact VwN.unsure (noneEq_noFill hn) (VwG.toN h0)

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

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.VwG.ofFrontW
#print axioms Formalization.SkaModel.Total.VwN.noneReg
#print axioms Formalization.SkaModel.RunSpec.kerf_vw
#print axioms Formalization.SkaModel.RunSpec.kerf_then_vw
