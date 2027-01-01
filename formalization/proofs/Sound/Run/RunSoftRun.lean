import proofs.Sound.Run.RunSoftInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # RUN-S: the gates of `+soft-split` and `+soft-into` as equations of runs

`softSplit_law` and `softInto_law` compare the hooks of the state before and after the gate at the block of the
bond of the call (`Hook.RespK`).  This file joins them to `RunS`.

1. `Hook.Resp.toK`: hooks that respect the stores respect them up to no op.
2. `RunS_prepK`: **the run of a state with ops in front of its blocks, the blocks of bonds too**, against the run
   of the state without them, from `runSoft_heads` of `RunMedeSoft.lean`.  (`RunS_prepX` of `RunSoftWalk.lean`
   asks no op in front of the block of a bond.)  (DOM) is a field of `StOK`, so it asks no premise.
3. `gate_run`: the run after a gate that retires one soft label, puts ops in front of the block of the bond of
   its call and names pieces anew, against the run before.
4. `softSplit_run`, `softInto_run`: (SPLIT) and (INTO) for ONE entry at a soft label, as equations of `RunS`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. Hooks with no op -/

/-- Hooks that respect the stores respect them up to the empty list of ops. -/
theorem Hook.Resp.toK {N : Nat} {P : Regs → Prop} {J : Jmp → Prop} (O : Oracle σ) (scry : Noun) {X X' : Hook σ}
    {o : Nat} (h : Hook.Resp N P J X X' o) : Hook.RespK O scry N P J [] X X' o := by
  refine ⟨fun st tr a a' hA hp => ?_, h.jump⟩
  have this := h.fill a a' hA hp
  rcases hx : X.fill o a with _ | _ | b <;> rcases hy : X'.fill o a' with _ | _ | b' <;> rw [hx, hy] at this
  · exact trivial
  · exact False.elim this
  · exact False.elim this
  · exact False.elim this
  · exact trivial
  · exact False.elim this
  · exact False.elim this
  · exact False.elim this
  · exact ⟨b', A 0, runOps_nil O scry _ _ _, this.1, this.2⟩

/-! ## 2. The run with ops in front of the blocks of bonds -/

/-- **The run of a state with ops `K` in front of its blocks, the blocks of bonds too**, against the run of the
state without them, from a block `o` that is no block of a bond: the same, when at every block that is no block
of a bond the entry of the one side is the entry of the other with the ops (`EntryRel`), at every block of a
bond the requests at the block do the same and the hooks of the two states respect the stores up to the ops
(`Hook.RespK`), and no soft call is opened. -/
theorem RunS_prepK {s s' : GenSf TM} (hok : StOK s) (K : Nat → List Pole)
    (hKp : ∀ x, endsPlain (K x) = true)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (ho : o < s.g.bo) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.RespK w.O gul s.g.re (fun _ => True) J (K x) (softX w.O gul s (L ++ w.frames))
        (softX w.O gul s' (L' ++ w.frames)) x)
    (hE : ∀ x, HoonMap.get s.soft x = none → (HoonMap.get (unpM s.g) x).isSome = true →
      ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O gul s.g.re (fun _ => True) (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hEB : ∀ x e, HoonMap.get s.soft x = some e → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O gul s.g.re (fun _ => True) [] st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x))) :
    RunS (gul := gul) w s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have hdom := hok.dom
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_heads (N := s.g.re) (fun x => x < s.g.bo) (fun x => (HoonMap.get s.soft x).isSome = true) K
    (fun _ _ => True) (fun _ _ => True) (fun _ => Stable.true _) (fun _ => Stable.true _)
    (fun x _ _ => hKp x) (fun x _ => hunp x) ?hreg (fun _ _ _ _ _ _ _ _ _ _ => trivial) ?hE ?hX ?hXB ?hEB ?hBs
    w.st w.store w.store w.trace (jmp0 o) ho (fun r hr => by simp [jmp0] at hr) (Agree.refl _ _)
    (fun _ => trivial)
  case hreg =>
    intro x b _ hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    exact ((unpM_targets hok rank hrank hb).2 j.there
      (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)).1
  case hE =>
    intro x _ hxB hbx st tr a a' hA
    cases he : HoonMap.get s.soft x with
    | none => exact hE x he hbx st tr a a' hA
    | some e => rw [he] at hxB; exact absurd rfl hxB
  case hX =>
    intro x _ hxB
    cases he : HoonMap.get s.soft x with
    | none => exact ⟨softX_inert he, softX_inert (hX x he)⟩
    | some e => rw [he] at hxB; exact absurd rfl hxB
  case hXB =>
    intro x _ hxB
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hxB; cases hxB
    | some e =>
      refine hR x e he _ (fun hk => ⟨hok.soft.out x e he hk, rfl, fun h => ?_⟩)
      have h' : (HoonMap.get s.soft e.out).isSome = true := h
      rw [hdom.out x e he hk] at h'; cases h'
  case hEB =>
    intro x _ hxB st tr a a' hA _
    cases he : HoonMap.get s.soft x with
    | none => rw [he] at hxB; cases hxB
    | some e => exact hEB x e he st tr a a' hA
  case hBs =>
    intro x b _ hxB hb j hj hjB
    cases hc : HoonMap.get s.soft j.there with
    | none => rw [hc] at hjB; cases hjB
    | some c =>
      have := (hdom.predU x b hb j hj c hc).2
      rw [this] at hxB; cases hxB

/-! ## 3. The run after a gate at one soft label -/

/-- A request at a label of another call is none of the requests at the labels of the call `x`. -/
theorem pend_cons_other {s : GenSf TM} {q : Req} {p : SoftPart} (hq : HoonMap.get s.sofp q.o = some p) {x : Nat}
    (hx : p.o ≠ x) (M : List Req) : pend s (q :: M) x = pend s M x := by
  unfold pend
  rw [List.filter_cons, atBond_at hq x]
  simp [hx]

theorem pend_app_other {s : GenSf TM} {x : Nat} : ∀ (Pc : List Req) (M : List Req),
    (∀ q ∈ Pc, ∃ r, HoonMap.get s.sofp q.o = some r ∧ r.o ≠ x) → pend s (Pc ++ M) x = pend s M x
  | [], _, _ => rfl
  | q :: Pc, M, h => by
    obtain ⟨r, hr, hrx⟩ := h q List.mem_cons_self
    rw [List.cons_append, pend_cons_other hr hrx,
      pend_app_other Pc M (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]

set_option maxHeartbeats 800000 in
/-- **The run after a gate at one soft label, against the run before.**  The gate retires the label of the
request `E` (a label of the call `p.o`), puts the ops `K` in front of the body of the block of the bond `p.o`,
and names the pieces anew: the requests `Pc` are at new labels of the same call.  The other requests `R` and
those of the frames are at old blocks and labels.  When the hooks of the two states at the block of the bond
respect the stores up to `K` (`Hook.RespK`: `softSplit_law`, `softInto_law`), the run of the state after under
`Pc` in front of `R` is the run of the state before under `E` in front of `R`, from any old block that is no
block of a bond. -/
theorem gate_run (w : World σ) {s s' : GenSf TM} (hok : StOK s) {p : SoftPart} {K : List Pole} {g1 : Gen TM}
    (E : Req) (Pc R : List Req)
    (hg : HoonMap.get s.sofp E.o = some p) (hKp : PlainOps K)
    (hprep : Prep (fun z => if z = p.o then K else []) s.g g1)
    (hKc : ∀ q ∈ K, ∀ z ∈ Opt.poleRegs q, HoonMap.get s.g.cond z = none)
    (hsoft : s'.soft = s.soft) (hgg : s'.g = { g1 with bo := s'.g.bo })
    (hkeep : ∀ l, l < s.g.bo → l ≠ E.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l)
    (hPc : ∀ q ∈ Pc, s.g.bo ≤ q.o ∧ ∃ r, HoonMap.get s'.sofp q.o = some r ∧ r.o = p.o)
    (hRo : ∀ q ∈ R ++ w.frames, q.o ≠ E.o ∧ q.o < s.g.bo)
    (hRlt : ∀ q ∈ R ++ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hresp : ∀ c, HoonMap.get s.soft p.o = some c → ∀ J : Jmp → Prop, (c.kin ≠ 1 → J (jmp0 c.out)) →
      Hook.RespK w.O gul s.g.re (fun _ => True) J K (softX w.O gul s (E :: (R ++ w.frames)))
        (softX w.O gul s' (Pc ++ (R ++ w.frames))) p.o)
    (o : Nat) (ho : o < s.g.bo) (hso : HoonMap.get s.soft o = none) :
    RunS (gul := gul) w s' (jmp0 o) (Pc ++ R) = RunS (gul := gul) w s (jmp0 o) (E :: R) := by
  have hcond : s'.g.cond = s.g.cond := by
    rw [hgg]; show g1.cond = _; rw [hprep.rest]
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
  have hpo : (HoonMap.get s.soft p.o).isSome = true := hok.sofp E.o p hg
  have hEo : E.o < s.g.bo ∧ HoonMap.get s.g.blocks E.o = none := hok.soft.lab E.o p hg
  -- the requests at a block are the same
  have hfil : ∀ x, (HoonMap.get s.g.blocks x).isSome = true →
      ((Pc ++ R) ++ w.frames).filter (·.o == x) = ((E :: R) ++ w.frames).filter (·.o == x) := by
    intro x hx
    have hxbo : x < s.g.bo := by
      cases hb : HoonMap.get s.g.blocks x with
      | none => rw [hb] at hx; cases hx
      | some b => exact (hok.lab x b hb).1
    have hxe : E.o ≠ x := fun e0 => by rw [← e0, hEo.2] at hx; cases hx
    have hnil : Pc.filter (·.o == x) = [] := List.filter_eq_nil_iff.2 (fun q hq => by
      have := (hPc q hq).1
      simp only [beq_iff_eq]; omega)
    rw [List.append_assoc, List.filter_append, hnil, List.cons_append, filter_cons_ne hxe]
    rfl
  refine RunS_prepK hok (fun z => if z = p.o then K else [])
    (fun z => by by_cases hz : z = p.o
                 · rw [ite_eq_left hz]; exact hKp.ends
                 · rw [ite_eq_right hz]; rfl) ?hunp o ho hso w _ _
    (fun x hx => by rw [hsoft]; exact hx) ?hR ?hE ?hEB
  case hunp =>
    intro x
    rw [hunp1]
    exact unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [ite_eq_left hz] at hq; exact hKc q hq y hy
      · rw [ite_eq_right hz] at hq; cases hq) x
  case hE =>
    intro x hx hbx st tr a a' hA
    have hxp : x ≠ p.o := fun e0 => by rw [← e0, hx] at hpo; cases hpo
    rw [ite_eq_right hxp, hfil x (by rw [← isSome_unpM]; exact hbx)]
    exact entryRel_same w.O gul st tr rfl hA
  case hEB =>
    intro x c hc st tr a a' hA
    rw [hfil x (hok.soft.key x c hc)]
    exact entryRel_same w.O gul st tr rfl hA
  case hR =>
    intro x c hc J hJ
    by_cases hxp : x = p.o
    · rw [ite_eq_left hxp, hxp, List.cons_append, List.append_assoc]
      exact hresp c (by rw [← hxp]; exact hc) J hJ
    · rw [ite_eq_right hxp]
      have hp0 : pend s ((E :: R) ++ w.frames) x = pend s (R ++ w.frames) x := by
        rw [List.cons_append, pend_cons_other hg (fun e0 => hxp e0.symm)]
      have hp : pend s' ((Pc ++ R) ++ w.frames) x = pend s ((E :: R) ++ w.frames) x := by
        rw [hp0, List.append_assoc,
          pend_app_other Pc _ (fun q hq => by
            obtain ⟨_, r, hr, hro⟩ := hPc q hq
            exact ⟨r, hr, fun e0 => hxp (by rw [← e0, hro])⟩),
          pend_congr_sofp _ (fun q hq => hkeep q.o (hRo q hq).2 (hRo q hq).1)]
      refine (softX_resp (Stable.true _) w.O gul hc (by rw [hsoft]; exact hc) (fun z _ => by rw [hcond]) hp
        ?_ (hok.soft.regs x c hc).1 (fun hk => (hok.soft.pros x c hc hk).1) (fun z hz => (hok.soft.req x c hc z hz).2)
        ?_ J hJ).toK w.O gul
      · intro z hz
        have h1 := (hok.soft.req x c hc z hz).1
        unfold unproxy
        cases hcz : HoonMap.get s.g.cond z.1 with
        | none => exact h1
        | some w' => exact (hok.cond _ w' hcz).2
      · intro ts hts t ht r hr
        rw [hp0] at hts
        obtain ⟨q, hq, e1⟩ := pend_regs hts t ht
        rw [e1] at hr
        exact hRlt q (List.mem_filter.1 hq).1 r hr

/-! ## 4. (SPLIT) and (INTO) for one entry at a soft label -/

/-- **(SPLIT) for one entry at a soft label, as an equation of runs** (`+soft-split`).  The run
of the state after, with the head `x` requested at the labels of the head's pieces and the tail `y` at those of
the tail's, is the run of the state before with the cell `[x y]` requested at the label of the entry; the other
requests `R` stay.  From any old block that is no block of a bond, in any forms.

Asked of the entry: its need has no `%lax`, names no register twice, its registers are below `re-gen` and are
no proxies.  Asked of the other requests and of the frames: none is at the label of the entry, their labels are
below `bo-gen`, their registers are below `re-gen` and are no registers of the entry.  Asked of the records of
the call: no register of the entry is in the need of a recorded request. -/
theorem softSplit_run (w : World σ) {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (R : List Req) (hRo : ∀ q ∈ R ++ w.frames, q.o ≠ e.o ∧ q.o < s.g.bo)
    (hRr : ∀ q ∈ R ++ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ flattenNeed e.sure.ned)
    (hrec : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      ∀ z ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed z.2.1)
    (x y : Noun) (f fh ft : Form) (o : Nat) (ho : o < s.g.bo) (hso : HoonMap.get s.soft o = none) :
    RunS (gul := gul) w s' (jmp0 o) (bh.map (fun b => (⟨b.o, b.sure, x, fh⟩ : Req)) ++
        bt.map (fun b => (⟨b.o, b.sure, y, ft⟩ : Req)) ++ R) =
      RunS (gul := gul) w s (jmp0 o) ((⟨e.o, e.sure, Noun.cell x y, f⟩ : Req) :: R) := by
  obtain ⟨p, K, g1, sh, st, hg, hprep, hKp, hK, hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsh, hst,
    hnd', hregs, nl1, nl2, hresp⟩ := softSplit_law (P := fun _ => True) w.O gul h hok hnl hnd hreg
      (Stable.true _) (fun _ _ _ _ _ => trivial) (R ++ w.frames) hRo hRr x y f fh ft
  refine gate_run w hok (⟨e.o, e.sure, Noun.cell x y, f⟩ : Req) _ R hg hKp hprep ?_ hsoft hgg hkeep ?_ hRo
    (fun q hq r hr => (hRr q hq r hr).1) ?_ o ho hso
  · intro q hq z hz
    rcases (hK q hq z hz).2 with h1 | h1
    · exact hnc z h1
    · exact cond_none_of_ge hok h1
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, _, _, r, hr, hro⟩ := hents b (List.mem_append_left _ hb)
      exact ⟨h1, r, hr, hro⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, _, _, r, hr, hro⟩ := hents b (List.mem_append_right _ hb)
      exact ⟨h1, r, hr, hro⟩
  · intro c hc J hJ
    exact hresp c hc (hrec p c hg hc) J hJ

/-- **(INTO) for one entry at a soft label, as an equation of runs** (`+soft-into`), when the
edited noun `r` has a part at `axe`, so that `r` with the new part `d` there is `x`.  The run of the state after,
with `d` requested at the labels of the pieces `bd` and `r` at those of the pieces `out`, is the run of the state
before with `x` requested at the label of the entry; the other requests `R` stay.  (When `r` has no part at
`axe` the law (INTO) needs nothing of the entries: the look at `axe` that `+into-sure` adds to the sure need
fails on entry to the new block.)  The hypotheses are those of `softSplit_run`. -/
theorem softInto_run (w : World σ) {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (R : List Req) (hRo : ∀ q ∈ R ++ w.frames, q.o ≠ e.o ∧ q.o < s.g.bo)
    (hRr : ∀ q ∈ R ++ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ flattenNeed e.sure.ned)
    (hrec : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      ∀ z ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed z.2.1)
    (d r x : Noun) (hx : edit? axe d r = some x) (f fd fr : Form) (o : Nat) (ho : o < s.g.bo)
    (hso : HoonMap.get s.soft o = none) :
    RunS (gul := gul) w s' (jmp0 o) (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
        out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R) =
      RunS (gul := gul) w s (jmp0 o) ((⟨e.o, e.sure, x, f⟩ : Req) :: R) := by
  obtain ⟨p, K, g1, hg, ha, hprep, hKp, hK, hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hpc, hresp⟩ :=
    softInto_law (P := fun _ => True) w.O gul h hok hnl hnd hreg (Stable.true _) (fun _ _ _ _ _ => trivial)
      (R ++ w.frames) hRo hRr d r f fd fr
  refine gate_run w hok (⟨e.o, e.sure, x, f⟩ : Req) _ R hg hKp hprep ?_ hsoft hgg hkeep ?_ hRo
    (fun q hq r hr => (hRr q hq r hr).1) ?_ o ho hso
  · intro q hq z hz
    rcases (hK q hq z hz).2 with h1 | h1
    · exact hnc z h1
    · exact cond_none_of_ge hok h1
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, _, _, r', hr, hro⟩ := hents b (List.mem_append_left _ hb)
      exact ⟨h1, r', hr, hro⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, _, _, r', hr, hro⟩ := hents b (List.mem_append_right _ hb)
      exact ⟨h1, r', hr, hro⟩
  · intro c hc J hJ
    exact (hresp c hc (hrec p c hg hc) J hJ).1 x hx

/-! ## 6. (NODES): the failing tries of the requests at the labels of one call are at different nodes

`NodesOK` (a clause of `SoftDom`, so of `StOK`; `RunHop.lean`) says that two live labels of one call name parts
of the callee's subject of which none holds the other.  The tries of one cut are under the node of its noun
(`softCut_nodes`).  So the tries of the cut of the nouns at different labels of one call are at different nodes:
what `splitCut_thisW` and the lemmas on the order of the tries ask, for the requests of the
goal's need in the state before `+split` or `+into`. -/

/-- The tries of the cut of nouns whose nodes are apart are at different nodes, each under the node of its
noun. -/
theorem cutAll_nodes (sur : NeedOrd) (k : Sock) : ∀ (ts : List Taken) (c : Cut),
    ts.Pairwise (fun a b => NApart a.node b.node) → cutAll sur k ts = some c →
    (∀ t ∈ c.tries, ∃ a ∈ ts, a.node ≠ 0 ∧ under a.node t.1) ∧ (c.tries.map (·.1)).Nodup
  | [], c, _, h => by
    rw [cutAll_nil] at h; cases h
    exact ⟨fun t ht => (by cases ht), List.nodup_nil⟩
  | a :: rest, c, hp, h => by
    have hp' := List.pairwise_cons.1 hp
    rw [show a :: rest = [a] ++ rest from rfl, cutAll_append] at h
    cases ha : cutAll sur k [a] with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hr : cutAll sur k rest with
      | none => rw [ha, hr] at h; cases h
      | some y =>
        rw [ha, hr] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨i1, i2⟩ := cutAll_nodes sur k rest y hp'.2 hr
        rw [cutAll_one] at ha
        cases hc1 : cutOne sur k a with
        | none => rw [hc1] at ha; cases ha
        | some c0 =>
          rw [hc1] at ha
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          have hsc : softCut sur k a.ned a.v a.node a.pre = some c0 := by
            unfold cutOne at hc1
            split at hc1
            · exact hc1
            · cases hc1
          obtain ⟨s1, s2⟩ := softCut_nodes sur k a.ned a.v a.node a.pre c0 hsc
          show (∀ t ∈ (c0.tries ++ []) ++ y.tries, ∃ a' ∈ a :: rest, a'.node ≠ 0 ∧ under a'.node t.1) ∧
            (((c0.tries ++ []) ++ y.tries).map (fun (t : Nat × Noun × Need) => t.1)).Nodup
          rw [List.append_nil]
          refine ⟨fun t ht => ?_, ?_⟩
          · rcases List.mem_append.1 ht with ht | ht
            · exact ⟨a, List.mem_cons_self .., s1 t ht⟩
            · obtain ⟨b, hb, r⟩ := i1 t ht
              exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
          · rw [List.map_append]
            refine List.nodup_append.2 ⟨s2, i2, fun u hu v hv e => ?_⟩
            obtain ⟨t1, ht1, rfl⟩ := List.mem_map.1 hu
            obtain ⟨t2, ht2, rfl⟩ := List.mem_map.1 hv
            obtain ⟨b, hb, hb0, hbu⟩ := i1 t2 ht2
            obtain ⟨ha0, hau⟩ := s1 t1 ht1
            rw [← e] at hbu
            rcases hp'.1 b hb with h0 | h0 | ⟨n1, n2⟩
            · exact ha0 h0
            · exact hb0 h0
            · rcases under_comp (by omega) (by omega) t1.1 hau hbu with h3 | h3
              · exact n1 h3
              · exact n2 h3

/-- The nouns of requests at different labels of one call have nodes that are apart: each is the node of the
label of its request. -/
theorem pend_nodes {s : GenSf TM} (hN : NodesOK s.sofp) (o : Nat) : ∀ (rq : List Req) (ts : List Taken),
    (rq.map (·.o)).Nodup → pend s rq o = some ts →
    ts.Pairwise (fun a b => NApart a.node b.node) ∧
    ∀ a ∈ ts, ∃ q ∈ rq, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ a.node = p.node
  | [], ts, _, h => by
    have h' : some ([] : List Taken) = some ts := h
    cases h'
    exact ⟨List.Pairwise.nil, fun a ha => (by cases ha)⟩
  | q :: L, ts, hnd, h => by
    have hnd' := List.nodup_cons.1 (show (q.o :: L.map (·.o)).Nodup from hnd)
    have skip : pend s L o = some ts →
        ts.Pairwise (fun a b => NApart a.node b.node) ∧
        ∀ a ∈ ts, ∃ q' ∈ q :: L, ∃ p, HoonMap.get s.sofp q'.o = some p ∧ p.o = o ∧ a.node = p.node := by
      intro h1
      obtain ⟨i1, i2⟩ := pend_nodes hN o L ts hnd'.2 h1
      exact ⟨i1, fun a ha => by
        obtain ⟨q', hq', r⟩ := i2 a ha
        exact ⟨q', List.mem_cons_of_mem _ hq', r⟩⟩
    cases hq : HoonMap.get s.sofp q.o with
    | none => rw [pend_cons_none hq] at h; exact skip h
    | some p =>
      by_cases hpo : p.o = o
      · have hb : atBond s o q = true := by rw [atBond_at hq o]; simp [hpo]
        unfold pend at h
        rw [List.filter_cons_of_pos hb, List.mapM_cons] at h
        cases ht : takePend s q with
        | none =>
          rw [ht] at h
          have h' : (Option.none : Option (List Taken)) = some ts := h
          cases h'
        | some t =>
          cases hr : (L.filter (atBond s o)).mapM (takePend s) with
          | none =>
            rw [ht, hr] at h
            have h' : (Option.none : Option (List Taken)) = some ts := h
            cases h'
          | some R =>
            rw [ht, hr] at h
            have h' : some (t :: R) = some ts := h
            cases h'
            obtain ⟨i1, i2⟩ := pend_nodes hN o L R hnd'.2 hr
            have etn : t.node = p.node := by
              unfold takePend at ht
              rw [hq] at ht
              simp only [Option.bind_some] at ht
              split at ht
              · cases ht; rfl
              · cases ht
            refine ⟨List.pairwise_cons.2 ⟨fun b hb' => ?_, i1⟩, fun a ha => ?_⟩
            · obtain ⟨q', hq', p', hp', ho', en'⟩ := i2 b hb'
              rw [etn, en']
              exact hN q.o q'.o p p' hq hp' (fun e => hnd'.1 (List.mem_map.2 ⟨q', hq', e.symm⟩))
                (hpo.trans ho'.symm)
            · rcases List.mem_cons.1 ha with rfl | ha
              · exact ⟨q, List.mem_cons_self .., p, hq, hpo, etn⟩
              · obtain ⟨q', hq', r⟩ := i2 a ha
                exact ⟨q', List.mem_cons_of_mem _ hq', r⟩
      · rw [pend_cons_other hq hpo] at h; exact skip h

/-- **(NODES) as the laws read it**: in a well formed state the failing tries of the requests at different
labels of one call are at different nodes.  No premise: `NodesOK` is a clause of `StOK`. -/
theorem nodes_tries {s : GenSf TM} (hok : StOK s) (sur : NeedOrd) (k : Sock) (o : Nat) {rq : List Req}
    (hnd : (rq.map (·.o)).Nodup) {ts : List Taken} (hp : pend s rq o = some ts) {c : Cut}
    (hc : cutAll sur k ts = some c) : (c.tries.map (·.1)).Nodup :=
  (cutAll_nodes sur k ts c (pend_nodes hok.dom.nodes o rq ts hnd hp).1 hc).2

end Formalization.SkaModel.RunSpec
