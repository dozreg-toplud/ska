import lemmas.Opt.FlatFinish
import lemmas.Total.SoftStepMean

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `SoftRum` from the register census of one `softEmit` (track TOT, run twenty-five)

`Opt.SoftRum` (`lemmas/Opt/FlatFinish.lean`, the optimization track's statement) is the one clause of the poison
certificate behind `+soft-done`: the view of the code behind the fold has `Opt.RumOK` at some set `R` of
registers (the registers `rum`, the parameter of the join of a deferred `%mean`).  It is no corollary of `MidN`:
it needs the census of every step (`SoftCensus`, `SoftFold.lean`).

* `RumRaw g N0 R`: the invariant of the fold, on the blocks as they are stored (no view): `R` lies in
  `[N0, re-gen)`; a jump that passes `~` goes into a block whose one parameter is in `R`; no jump passes a
  register of `R`, no `%mov` has its source in `R`, no op and no end really reads one.
* **`RumRaw.step`**: a step with a census keeps it, at `R` and the registers `rum` of the step.  An op that was
  there reads no register of `R` (the invariant) and no `rum` of the step (its registers are below `re-gen` in
  front of the step, `MidN.regs`); a new op reads below `N0` or what the step made, and no `rum` (the census).
* **`RumRaw.view`**: the view of a state of the invariant has `Opt.RumOK` at the same set, when the proxies and
  their bases are below `N0` (the renaming of the view fixes every register of `R` and sends none into `R`).
* **`softDoneL_rum`**: the fold, by `SoftStepN` (a theorem, `softStepN_of_tries`) for `MidN` at every state and
  `SoftCensus` for the census.
* **`softRum_of_census : SoftPre → SoftCensus → Opt.SoftRum`**.  `N0` is `re-gen` at the state behind
  `+coerce-lazy`; the data of every open call are below it (`StOK.soft`), and no jump passes `~` there (the
  hypothesis of `SoftRum`).

`SoftCensus` (`SoftFold.lean`) is a THEOREM since 2026-12-23, `softCensus` below: the calls without a request
(`census_noreq`), the requests whose cuts hand on no cell (second conclusion of `softStep_notry`), the tries of a
call and of a tail call (second conclusions of `softStep_call`, `softStep_tail`), and the deferred `%mean` (second
conclusion of `softStep_mean`, the one step whose set of registers `rum` is not empty).  So
**`softRum_of_softPre : SoftPre → Opt.SoftRum`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)

/-- The source of a `%mov`: the op is that `%mov`. -/
theorem movSrc_eq {p : Pole} {sr : Nat} (h : Glue.movSrc p = some sr) : ∃ d, p = Pole.mov sr d := by
  cases p <;> first | (cases h; exact ⟨_, rfl⟩) | cases h

/-- **The invariant of the fold over `+soft-done`**, on the stored blocks. -/
structure RumRaw (g : Comp.Gen TM) (N0 : Nat) (R : Nat → Prop) : Prop where
  /-- a register of `R` was made in the fold -/
  rng : ∀ r, R r → N0 ≤ r ∧ r < g.re
  /-- a jump that passes `~` goes into a block whose one parameter is in `R` -/
  non : ∀ k b j, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∈ j.args →
    ∃ bt rum, HoonMap.get g.blocks j.there = some bt ∧ bt.par = [rum] ∧ R rum
  /-- no jump passes a register of `R` -/
  arg : ∀ k b j r, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → some r ∈ j.args → ¬ R r
  /-- no `%mov` has its source in `R` -/
  mov : ∀ k b p sr, HoonMap.get g.blocks k = some b → p ∈ b.body → Glue.movSrc p = some sr → ¬ R sr
  /-- no op really reads a register of `R` -/
  rd : ∀ k b p r, HoonMap.get g.blocks k = some b → p ∈ b.body → r ∈ Path.poleReads (A 1) p → ¬ R r
  /-- no end really reads a register of `R` -/
  fin : ∀ k b r, HoonMap.get g.blocks k = some b → r ∈ Path.finReads b.fin → ¬ R r

/-- **A step with a census keeps the invariant**, at `R` and the registers `rum` of the step. -/
theorem RumRaw.step {g g' : Comp.Gen TM} {N0 : Nat} {R Rm : Nat → Prop} (h : RumRaw g N0 R) (hN : N0 ≤ g.re)
    (hreg : ∀ k b, HoonMap.get g.blocks k = some b → ∀ x ∈ b.body.flatMap poleRegs ++ finRegs b.fin, x < g.re)
    (hC : Census g g' N0 Rm) : RumRaw g' N0 (fun r => R r ∨ Rm r) := by
  have hcr : ∀ r, CenReg N0 g.re Rm r → ¬ (R r ∨ Rm r) := by
    rintro r ⟨h1, h2⟩ (c | c)
    · have := h.rng r c; omega
    · exact h2 c
  have hold : ∀ r, r < g.re → ¬ R r → ¬ (R r ∨ Rm r) := by
    rintro r hr h1 (c | c)
    · exact h1 c
    · have := (hC.rng r c).1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro r (c | c)
    · have := h.rng r c; have := hC.re; omega
    · have := hC.rng r c; omega
  · intro k b j hb hj hn
    rcases hC.non k b j hb hj hn with ⟨k0, b0, hb0, hj0⟩ | ⟨bt, rum, hbt, hp, hr⟩
    · obtain ⟨bt, rum, hbt, hp, hr⟩ := h.non k0 b0 j hb0 hj0 hn
      obtain ⟨bt', hbt', hp'⟩ := hC.keep _ bt hbt
      exact ⟨bt', rum, hbt', by rw [hp', hp], Or.inl hr⟩
    · exact ⟨bt, rum, hbt, hp, Or.inr hr⟩
  · intro k b j r hb hj hr
    rcases hC.arg k b j r hb hj hr with ⟨k0, b0, j0, hb0, hj0, hr0⟩ | c
    · exact hold r (hreg k0 b0 hb0 r (List.mem_append_right _ (jmpArg_regs hj0 hr0)))
        (h.arg k0 b0 j0 r hb0 hj0 hr0)
    · exact hcr r c
  · intro k b p sr hb hp hs
    obtain ⟨d, ep⟩ := movSrc_eq hs
    rcases hC.ops k b p hb hp with ⟨k0, b0, hb0, hp0⟩ | c
    · refine hold sr (hreg k0 b0 hb0 sr (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp0, ?_⟩)))
        (h.mov k0 b0 p sr hb0 hp0 hs)
      rw [ep]
      simp [poleRegs]
    · exact hcr sr (c.2 sr d ep)
  · intro k b p r hb hp hr
    rcases hC.ops k b p hb hp with ⟨k0, b0, hb0, hp0⟩ | c
    · exact hold r (hreg k0 b0 hb0 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp0, poleReads_regs hr⟩)))
        (h.rd k0 b0 p r hb0 hp0 hr)
    · exact hcr r (c.1 r hr)
  · intro k b r hb hr
    rcases hC.fin k b r hb hr with ⟨k0, b0, hb0, hr0⟩ | c
    · exact hold r (hreg k0 b0 hb0 r (List.mem_append_right _ (Glue.finReads_sub hr0))) (h.fin k0 b0 r hb0 hr0)
    · exact hcr r c

/-- **The view of a state of the invariant has `Opt.RumOK`**, when every proxy and its base are below `N0`. -/
theorem RumRaw.view {g : Comp.Gen TM} {N0 : Nat} {R : Nat → Prop} (h : RumRaw g N0 R)
    (hc : ∀ k e, HoonMap.get g.cond k = some e → k < N0 ∧ e.1 < N0) (o : Nat) (giv : List Nat) :
    Opt.RumOK (midView g o giv (fun _ => [])) R := by
  -- the renaming sends no register into `R` but a register of `R`, and fixes those
  have hu : ∀ x, R (unproxy g.cond x) → unproxy g.cond x = x := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => exact unproxy_fix e
    | some v =>
      have h1 : unproxy g.cond x = v.1 := by unfold unproxy; rw [e]
      rw [h1] at hx
      have := (h.rng _ hx).1
      have := (hc x v e).2
      omega
  have hfix : ∀ x, R x → unproxy g.cond x = x := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => exact unproxy_fix e
    | some v =>
      have := (h.rng x hx).1
      have := (hc x v e).1
      omega
  have hblk : ∀ o1 b, midView g o giv (fun _ => []) o1 = some b →
      (o1 = 0 ∧ b = ⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩) ∨
      (o1 ≠ 0 ∧ ∃ c, HoonMap.get g.blocks o1 = some c ∧
        b = ⟨c.par.map (unproxy g.cond), (c.body ++ []).map (renPole (unproxy g.cond)),
          renFin (unproxy g.cond) c.fin⟩) := by
    intro o1 b hb
    unfold midView at hb
    by_cases k0 : o1 = 0
    · rw [if_pos k0] at hb
      exact Or.inl ⟨k0, (Option.some.inj hb).symm⟩
    · rw [if_neg k0] at hb
      obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.mp hb
      exact Or.inr ⟨k0, c, hc', rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- none_arg
    intro o1 b j bt a hb hj hbt ha ha2
    have hn : Option.none ∈ j.args := ha2 ▸ (List.of_mem_zip ha).2
    rcases hblk o1 b hb with ⟨_, rfl⟩ | ⟨_, c, hc', rfl⟩
    · simp only [getJmps, List.mem_singleton] at hj
      subst hj
      cases hn
    · have hj1 : j ∈ (getJmps c.fin).map (renJmp (unproxy g.cond)) := by
        rw [← Opt.getJmps_renFin]; exact hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj1
      have hn0 : Option.none ∈ j0.args := by
        obtain ⟨x, hx, e⟩ := List.mem_map.mp
          (show Option.none ∈ j0.args.map (Option.map (unproxy g.cond)) from hn)
        cases x with
        | none => exact hx
        | some y => cases e
      obtain ⟨bt0, rum, hbt0, hp, hr⟩ := h.non o1 c j0 hc' hj0 hn0
      rcases hblk _ bt hbt with ⟨_, rfl⟩ | ⟨_, c2, hc2, rfl⟩
      · cases (List.of_mem_zip ha).1
      · have hc2' : HoonMap.get g.blocks j0.there = some c2 := hc2
        rw [hbt0] at hc2'
        cases hc2'
        have ha1 : a.1 ∈ bt0.par.map (unproxy g.cond) := (List.of_mem_zip ha).1
        rw [hp] at ha1
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha1
        rw [ha1, hfix rum hr]
        exact hr
  · -- no_arg
    intro o1 b j r hb hj hr hR
    rcases hblk o1 b hb with ⟨_, rfl⟩ | ⟨_, c, hc', rfl⟩
    · simp only [getJmps, List.mem_singleton] at hj
      subst hj
      cases hr
    · have hj1 : j ∈ (getJmps c.fin).map (renJmp (unproxy g.cond)) := by
        rw [← Opt.getJmps_renFin]; exact hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj1
      obtain ⟨x, hx, e⟩ := List.mem_map.mp
        (show some r ∈ j0.args.map (Option.map (unproxy g.cond)) from hr)
      cases x with
      | none => cases e
      | some y =>
        have e' : unproxy g.cond y = r := Option.some.inj e
        rw [← e'] at hR
        exact h.arg o1 c j0 y hc' hj0 hx (by rw [← hu y hR]; exact hR)
  · -- no_mov
    intro o1 b q s hb hq hs hR
    rcases hblk o1 b hb with ⟨_, rfl⟩ | ⟨_, c, hc', rfl⟩
    · obtain ⟨y, _, e⟩ := List.mem_map.1 (show q ∈ giv.map fun x => Pole.imm (A 0) x from hq)
      rw [← e] at hs
      cases hs
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 hq
      rw [List.append_nil] at hp
      rw [← e, Opt.movSrc_ren] at hs
      cases hm : Glue.movSrc p with
      | none => rw [hm] at hs; cases hs
      | some sr =>
        rw [hm] at hs
        have e' : unproxy g.cond sr = s := Option.some.inj hs
        rw [← e'] at hR
        exact h.mov o1 c p sr hc' hp hm (by rw [← hu sr hR]; exact hR)
  · -- no_read
    intro o1 b q r hb hq hr hR
    rcases hblk o1 b hb with ⟨_, rfl⟩ | ⟨_, c, hc', rfl⟩
    · obtain ⟨y, _, e⟩ := List.mem_map.1 (show q ∈ giv.map fun x => Pole.imm (A 0) x from hq)
      rw [← e] at hr
      cases hr
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 hq
      rw [List.append_nil] at hp
      rw [← e, Opt.poleReads_renPole] at hr
      obtain ⟨r0, hr0, e2⟩ := List.mem_map.1 hr
      rw [← e2] at hR
      exact h.rd o1 c p r0 hc' hp hr0 (by rw [← hu r0 hR]; exact hR)
  · -- no_fin
    intro o1 b r hb hr hR
    rcases hblk o1 b hb with ⟨_, rfl⟩ | ⟨_, c, hc', rfl⟩
    · cases hr
    · rw [Opt.finReads_renFin] at hr
      obtain ⟨r0, hr0, e2⟩ := List.mem_map.1 hr
      rw [← e2] at hR
      exact h.fin o1 c r0 hc' hr0 (by rw [← hu r0 hR]; exact hR)

/-- **The fold over `+soft-done` keeps the invariant**, by the census of every step. -/
theorem softDoneL_rum (hS : SoftStepN) (hC : SoftCensus) {need : Bell → Option NeedOrd} (ent : Nat)
    (giv : List Nat) (N0 : Nat) :
    ∀ (l : List (Nat × SoftCall)) (s : GenSf TM) (gF : Comp.Gen TM) (R : Nat → Prop),
    AllOK need s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → TermL s.g.blocks s.g.bo →
    (∀ x ∈ l, SoftEnt False s.g (fun _ => 0) x.2) →
    (∀ x e, HoonMap.get s.soft x = some e → StartOK s x e (jmp0 ent)) → MidN s.g ent giv (reqOps s.soft) →
    N0 ≤ s.g.re → (∀ x ∈ l, CallLt N0 x.2) → RumRaw s.g N0 R →
    softDoneL softEmit l s.g = some ((), gF) → ∃ R', RumRaw gF N0 R' ∧ gF.cond = s.g.cond := by
  intro l
  induction l with
  | nil =>
    intro s gF R hA _ _ hmem _ _ _ hM hN hCL hRR hD
    have hD' : some ((), s.g) = some ((), gF) := hD
    cases hD'
    exact ⟨R, hRR, rfl⟩
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s gF R hA hnl hnd hmem hl hSE hst hM hN hCL hRR hD
    have hD' : (softEmit o e >>= fun _ => softDoneL softEmit rest) s.g = some ((), gF) := hD
    obtain ⟨⟨⟩, g1, e1, e2⟩ := bindC_some hD'
    have he := (hmem o e).2 List.mem_cons_self
    have hA1 : AllOK need (hyb s o g1) := allOK_hyb hA hnl he e1
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨B1, r1, I1⟩ := softEmit_inv (rk := False) (Q := fun _ => True) (r := fun _ => 0) e1 hM.live hl
      (fun h => h.elim) (hSE (o, e) List.mem_cons_self) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
      (fun _ _ => trivial) (fun _ => trivial)
    obtain ⟨π, hW⟩ := softEmit_wok hA.sok he e1
    have H : HStep need s o e π g1 := ⟨hA, he, hnl, hW⟩
    have hlt : (jmp0 ent).there < s.g.bo := by
      obtain ⟨b, hb, -⟩ := hM.ent
      exact (hl.lab _ _ hb).2
    have hmem' : ∀ x e', HoonMap.get (hyb s o g1).soft x = some e' ↔ (x, e') ∈ rest := by
      intro x e'
      constructor
      · intro h
        rw [hyb_soft] at h
        split at h
        · cases h
        · rename_i hxo
          rcases List.mem_cons.1 ((hmem x e').1 h) with h1 | h1
          · cases h1; exact absurd rfl hxo
          · exact h1
      · intro hx
        rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
        exact (hmem x e').2 (List.mem_cons_of_mem _ hx)
    obtain ⟨Rm, hCen⟩ := hC need s ent giv o e g1 N0 hA hnl he hl hst hM hN (hCL (o, e) List.mem_cons_self) e1
    obtain ⟨R', hR', hc'⟩ := ih (hyb s o g1) gF (fun r => R r ∨ Rm r) hA1 hnl hnd'.2 hmem' I1.loc
      (fun x hx => (by
        have E := (hSE x (List.mem_cons_of_mem _ hx)).lift I1 hl
        exact ⟨E.out, E.plain, E.last, fun h => h.elim⟩))
      (fun o2 e2 h2 => H.start (H.other h2).1 (H.other h2).2 hlt (hst o2 e2 (H.other h2).2))
      (hS need s ent giv o e g1 hA hnl he hl hst hM e1) (Nat.le_trans hN hCen.re)
      (fun x hx => hCL x (List.mem_cons_of_mem _ hx)) (hRR.step hN hM.regs.2.1 hCen) e2
    exact ⟨R', hR', hc'.trans hCen.cond⟩

/-- **`Opt.SoftRum` from the invariant of the open calls at s3 and the census of one `softEmit`.** -/
theorem softRum_of_census (hP : SoftPre) (hC : SoftCensus) : Opt.SoftRum := by
  intro env code nm nex s1 cape nedF g2 s3 g3 hes hno hsof hh hc ha hrun hpre hcol hco hM hsome hD
  obtain ⟨P, hR, hT, hst⟩ := hP env code nm nex s1 cape nedF g2 s3 hes hno hsof hh hc ha hrun hpre hcol hco
  obtain ⟨nex', s1', nedF', g2', bak, sur, hrun', -, hcol', -, -, -, -, -, -, -, hres⟩ :=
    memberRes_ret hsof hh hc ha cape (A 0)
  rw [hrun] at hrun'
  cases hrun'
  rw [hcol] at hcol'
  cases hcol'
  obtain ⟨-, T3, -, -⟩ := member_term hsof hh hc ha hres hco
  have hSE := member_softEnt hsof hh hc ha hres hco (rk := False) (rank := fun _ => 0) (fun h => h.elim)
  have hA : AllOK env.need ⟨s3.g, s3.soft, HoonMap.empty⟩ :=
    (hR.allOK hT).noLab fun l => HoonMap.get_empty l
  unfold Comp.softDone at hD
  rw [if_neg (by rw [hM.live]; exact Bool.false_ne_true)] at hD
  cases hl : softDoneL softEmit (TreapMap.tap s3.soft) s3.g with
  | none => rw [hl] at hD; cases hD
  | some p =>
    obtain ⟨⟨⟩, g⟩ := p
    rw [hl] at hD
    cases hD
    have hR0 : RumRaw s3.g s3.g.re (fun _ => False) :=
      ⟨fun _ h => h.elim, fun k b j hb hj hn => absurd hn (hsome k b j hb hj), fun _ _ _ _ _ _ _ h => h,
        fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    obtain ⟨R', hR', hcd⟩ := softDoneL_rum (softStepN_of_tries softStepTries01 softStepTries2) hC
      nex.th.there (flattenNeed nedF) s3.g.re (TreapMap.tap s3.soft)
      ⟨s3.g, s3.soft, HoonMap.empty⟩ g (fun _ => False) hA (fun x => HoonMap.get_empty x)
      (by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (TreapMap.tap_pairwise s3.soft).imp fun h => h.1)
      (fun x e => (TreapMap.mem_tap s3.soft x e).symm) T3.loc hSE hst hM (Nat.le_refl _)
      (fun x hx => by
        have hg : HoonMap.get s3.soft x.1 = some x.2 := (TreapMap.mem_tap s3.soft x.1 x.2).1 hx
        exact ⟨(hA.ok.soft.regs x.1 x.2 hg).1, (hA.ok.soft.regs x.1 x.2 hg).2, hA.ok.soft.req x.1 x.2 hg⟩)
      hR0 hl
    exact ⟨R', hR'.view (fun k e hk => hM.regs.2.2 k e (by rw [← hcd]; exact hk)) _ _⟩

/-- **`SoftCensus` from the census of ONE case**, the deferred `%mean` with tries (kind 2; `softStep_mean`, the
one step whose census has a register `rum`): the three other cases are theorems (`census_noreq`; the second
conclusions of `softStep_notry`, `softStep_tail`, `softStep_call`).  The hypothesis is `SoftCensus` restricted to
the calls with a request, with tries, of the kind 2 (the hypotheses of `SoftStepTries2`). -/
theorem softCensus_of_mean
    (h2 : ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (ent : Nat) (giv : List Nat) (o : Nat) (e : SoftCall)
      (g' : Comp.Gen TM) (N0 : Nat),
      AllOK need s → (∀ l, HoonMap.get s.sofp l = none) → HoonMap.get s.soft o = some e → e.req ≠ [] →
      HasTries s e → e.kin = 2 →
      TermL s.g.blocks s.g.bo → (∀ x e', HoonMap.get s.soft x = some e' → StartOK s x e' (jmp0 ent)) →
      MidN s.g ent giv (reqOps s.soft) → N0 ≤ s.g.re → CallLt N0 e → softEmit o e s.g = some ((), g') →
      ∃ Rm, Census s.g g' N0 Rm) : SoftCensus := by
  intro need s ent giv o e g' N0 hA hl he hterm hst hM hN0 hCL hE
  by_cases hr : e.req = []
  · exact ⟨_, census_noreq hr hE N0⟩
  · by_cases ht : HasTries s e
    · by_cases hk : e.kin = 2
      · exact h2 need s ent giv o e g' N0 hA hl he hr ht hk hterm hst hM hN0 hCL hE
      · obtain ⟨axs, opsC, topsC, g1, hax, hc, hnt⟩ := ht
        have hent : ent ≠ o ∧ ent ≠ e.last := ⟨(hst o e he).bond, (hst o e he).last⟩
        have hk2 := (hA.call o e he).kin
        by_cases h1 : e.kin = 1
        · exact ⟨_, (softStep_tail hA he h1 hax hc hnt hterm hent hM hE).2 N0 hN0 hCL⟩
        · exact ⟨_, (softStep_call hA he (by omega) hax hc hnt hterm hent hM hE).2 N0 hN0 hCL⟩
    · refine ⟨_, (softStep_notry hA he hr (fun axs opsC topsC g1 hax hc => ?_) hM hE).2 N0 hN0 hCL⟩
      cases hn : softTriesP topsC with
      | nil => rfl
      | cons t ts => exact absurd ⟨axs, opsC, topsC, g1, hax, hc, by rw [hn]; exact List.cons_ne_nil _ _⟩ ht

/-- **Every `softEmit` has a census** (`SoftCensus` is a theorem). -/
theorem softCensus : SoftCensus :=
  softCensus_of_mean fun need s ent giv o e g' N0 hA hl he hr ht hk hterm hst hM hN0 hCL hE => by
    obtain ⟨axs, opsC, topsC, g1, hax, hc, hnt⟩ := ht
    obtain ⟨epil, body, K2⟩ := (hA.call o e he).k2 hk hr
    exact (softStep_mean nedPar nedReq hA he hk hax hc hnt hterm (hst o e he) K2 hM hE).2 N0 hN0 hCL

/-- **`SoftRum` from the premise of the walk alone.** -/
theorem softRum_of_softPre (hP : SoftPre) : Opt.SoftRum :=
  softRum_of_census hP softCensus

#print axioms RumRaw.step
#print axioms RumRaw.view
#print axioms softRum_of_census
#print axioms softCensus_of_mean
#print axioms softCensus
#print axioms softRum_of_softPre

end Formalization.SkaModel.Total
