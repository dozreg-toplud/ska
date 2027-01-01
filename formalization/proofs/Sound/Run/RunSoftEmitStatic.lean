import proofs.Sound.Run.RunSoftWalkRun
import proofs.Sound.Run.RunConv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` with tries, unfolded

The static side of `+soft-emit` (the model `softEmit`, with the walks) for a call whose
cuts hand on a cell: what the state is after each of its steps.

1. `softConsM_static`: the registers of the ops of `+soft-cons` and the register it answers are below `re-gen`
   after.
2. `softEmitRest`, `softEmit_tries`: `softEmit` up to `+soft-cons`, the rest as a term.
3. `kind1_static`: a tail call (kind 1) on the flag path: the blocks `pes` and `fail`, the state of the loop of
   the tries (well formed, no call open), the loop, and the head and `last` rewritten. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

variable {mine : Formalization.SkaModel.Rets}

/-! ## 1. `+soft-cons`, statically -/

theorem lookup_mem_pair {tom : List (Nat × Nat)} {a b : Nat} (h : tom.lookup a = some b) : (a, b) ∈ tom := by
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp h
  rw [e]; exact List.mem_append_right _ List.mem_cons_self

/-- **The registers of `+soft-cons`**: where the registers of the need and of `tom` are below `re-gen`, the
register it answers and every register of its ops are below `re-gen` after. -/
theorem softConsM_static (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat),
      softConsM tom ned axe k g = some ((wal, kon, rub), g') →
      (∀ r ∈ flattenNeed ned, r < g.re) → (∀ p ∈ tom, p.2 < g.re) →
      g.re ≤ g'.re ∧ rub < g'.re ∧ ∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, x < g'.re
  | ned, axe, k, g, g', wal, kon, rub, hk, hn, ht => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      cases hnn : needHasNone ned with
      | false =>
        simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hk
        have hk' : some ((([] : List SoftWalk), ([] : List Pole), r'), g) = some ((wal, kon, rub), g') := hk
        cases hk'
        exact ⟨Nat.le_refl _, ht _ (lookup_mem_pair hl), fun p hp => by cases hp⟩
      | true =>
        simp only [hnn, ↓reduceIte] at hk
        obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, { g with re := g.re + 1 }) = some (res, g1) := e1
        cases e1'
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨Nat.le_succ _, Nat.lt_succ_self _, fun p hp => by cases hp⟩
    | none =>
      cases ned with
      | this r =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨Nat.le_refl _, hn rub (by simp [flattenNeed]), fun p hp => by cases hp⟩
      | both r h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨Nat.le_refl _, hn rub (by simp [flattenNeed]), fun p hp => by cases hp⟩
      | lax a b c d =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        simp [crashM] at hk
      | none =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := e1
        cases e1'
        cases k with
        | void => simp [crashM] at hk
        | mk c d =>
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨Nat.le_succ _, Nat.lt_succ_self _, fun p hp x hx => ?_⟩
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx
          exact Nat.lt_succ_self _
      | pair h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
        obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
        obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
        have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (r, g3) := e3
        cases e3'
        have hk' := Option.some.inj hk
        cases hk'
        obtain ⟨l1, r1, p1⟩ := softConsM_static tom h _ _ g g1 wh oh rh e1
          (fun r hr => hn r (by simp [flattenNeed, hr])) ht
        obtain ⟨l2, r2, p2⟩ := softConsM_static tom t _ _ g1 g2 wt ot rt e2
          (fun r hr => Nat.lt_of_lt_of_le (hn r (by simp [flattenNeed, hr])) l1)
          (fun p hp => Nat.lt_of_lt_of_le (ht p hp) l1)
        refine ⟨by show g.re ≤ g2.re + 1; omega, Nat.lt_succ_self _, fun p hp x hx => ?_⟩
        show x < g2.re + 1
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (hp | hp) | hp
        · have := p1 p hp x hx; omega
        · have := p2 p hp x hx; omega
        · subst hp
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | hx | hx <;> omega

/-- **The registers of the walks that `+soft-cons` gives**: the source of each, read through `cond.gen`, is
below `re-gen` after, and its result is a register that `+re` gave. -/
theorem cons_walks_regs {s : GenSf TM} (hok : StOK s) {topsC : List (Nat × Nat × Need)} {g1 g2 : Gen TM}
    (hre1 : s.g.re ≤ g1.re) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re) {ned : Need} {axe : Nat} {k : Sock}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat}
    (hcons : softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) ned axe k g1 = some ((wal, kon, rub), g2)) :
    g1.re ≤ g2.re ∧ ∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2 := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨_, hre2, hwS, _, _⟩ := soft_cons (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy) _ _ _ _ _ _
    _ _ _ hcons
  refine ⟨hre2, fun j hj => ?_⟩
  obtain ⟨a, _, _, x, hx⟩ := hwS j hj
  obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem_pair hx))
  have h1 := hsrc t ht
  have e2 : t.2.1 = j.1 := congrArg Prod.snd e1
  refine ⟨?_, a⟩
  by_cases hlt : j.1 < s.g.re
  · have := unproxy_lt hok hlt
    omega
  · rw [unproxy_ge hok (by omega)]
    omega

/-! ## 2. `+soft-emit` up to `+soft-cons` -/

/-- **The rest of `+soft-emit` behind `+soft-cons`** (the text of `softEmit` from `if s.kin = 2`): the head's
ops `ops`, the tries, the jumps `ht` of the head and `lt` of `last`, the terminator `hfin` of the head, the ops
`kon` of `+soft-cons` and their register `rub`. -/
def softEmitRest (mine : Rets) (o : Nat) (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (hfin : Termin) (wal : List SoftWalk) (kon : List Pole) (rub : Nat) : CM TM Unit :=
  if s.kin = 2 then softEmitMean s.aux s.out (fun fail => softFlag s ops tries ht lt fail) wal kon rub else do
  let pes ← (if s.kin = 1 then softBack mine [] s.b s.rin rub
    else if s.kin = 0 then do
      let opt ← retsRegs s.ret
      let mer ← retsRegs s.ret
      let (o0, orest) ← lest opt
      let movs ← liftO (movsOf mer s.pros)
      let merge ← emit ⟨mer, movs, Termin.hop (jmp0 s.out)⟩
      emir s.plain ⟨[], (match s.key with
          | some k => Pole.cam s.b (flattenNeed s.ned) o0 k
          | Option.none => callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) o0) :: rtls orest,
        Termin.hop ⟨opt.map some, merge⟩⟩
      let proPes ← re
      let pv ← retsRegs s.ret
      let kon' ← conv proPes s.ret pv
      emit ⟨[], (match s.key with
          | some k => Pole.csm s.b rub proPes k
          | Option.none => callOpR s.b s.rin Option.none (some rub) [] proPes) :: kon',
        Termin.hop ⟨pv.map some, merge⟩⟩
    else crashM : CM TM Nat)
  let fail0 ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
  let fail ← softWalksM wal fail0
  let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
  let g ← get
  match softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] with
  | none => crashM
  | some false => do
    let _ ← softFlag s ops tries ht lt fail
    pure ()
  | some true => do
    let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) lt.there
    emir s.head ⟨[], ops, hfin⟩
    emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩

set_option maxHeartbeats 1600000 in
/-- **`+soft-emit` of an open call whose cuts hand on a cell, up to `+soft-cons`**: the head and `last` are the
hops of (SHAPE), `last` has no op, `+soft-cons` answers, and the rest is `softEmitRest`. -/
theorem softEmit_tries {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit mine o e s.g = some ((), g'))
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) :
    ∃ bH wal kon rub g2,
      HoonMap.get s.g.blocks e.head = some bH ∧ bH.par = [] ∧ bH.fin = Termin.hop (jmp0 o) ∧
      HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ ∧
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
        some ((wal, kon, rub), g2) ∧
      softEmitRest mine o e (bH.body ++ (opsC ++ softMoves topsC)) (softTriesP topsC) (jmp0 o) (jmp0 e.plain) bH.fin
        wal kon rub g2 = some ((), g') := by
  have sh := hok.dom.shape o e he
  obtain ⟨bH, hbH, hpH, hfH⟩ := sh.head
  obtain ⟨bL, hbL, hpL, hfL⟩ := sh.last
  obtain ⟨hg1, _⟩ := cuts_gen hok he hR hc
  have hbl : g1.blocks = s.g.blocks := by have := congrArg Gen.blocks hg1; exact this
  have hreq : e.req ≠ [] := by
    intro h0
    rw [h0] at hc
    have e0 : some ((([] : List Pole), ([] : List (Nat × Nat × Need))), s.g) = some ((opsC, topsC), g1) := hc
    cases e0
    exact hnt rfl
  unfold softEmit at hE
  rw [ite_eq_right hreq, hax] at hE
  obtain ⟨⟨opsC', topsC'⟩, gc, hc', hE⟩ := bindC_some hE
  rw [hc] at hc'
  cases hc'
  dsimp only at hE
  split at hE
  · cases hE
  · obtain ⟨⟨hed, ht⟩, g1a, hh, hE⟩ := bindC_some hE
    obtain ⟨hb1, _, hf1, _, hg2, _⟩ := hopOf_some hh
    subst hg2
    rw [hbl, hbH] at hb1
    cases hb1
    obtain ⟨⟨bl0, lt⟩, g1b, hh2, hE⟩ := bindC_some hE
    obtain ⟨hb2, hp2, hf2, _, hg3, hbody⟩ := hopOf_some hh2
    subst hg3
    rw [hbl, hbL] at hb2
    cases hb2
    have elt : lt = jmp0 e.plain := by
      rw [hfL] at hf2
      cases hf2; rfl
    subst elt
    have ehl : ht = jmp0 o := by
      rw [hfH] at hf1
      cases hf1; rfl
    subst ehl
    obtain ⟨⟨wal, kon, rub⟩, g2, hk, hE⟩ := bindC_some hE
    have ebL : bL = ⟨[], [], Termin.hop (jmp0 e.plain)⟩ := by
      obtain ⟨p, b, f⟩ := bL
      simp only at hpL hfL
      have hb0 : b = [] := hbody rfl
      subst hpL; subst hfL; subst hb0; rfl
    refine ⟨bH, wal, kon, rub, g2, hbH, hpH, hfH, by rw [← ebL]; exact hbL, hk, ?_⟩
    exact hE

/-! ## 3. A tail call: the blocks `pes` and `fail` -/

theorem aliasDst_regs {p : Pole} {d : Nat} (h : Opt.aliasDst p = some d) : d ∈ Opt.poleRegs p := by
  cases p <;> simp_all [Opt.aliasDst, Opt.poleRegs]

/-- **A later state of `gen` that emits code, with the same `cond` and the old blocks**: what the loops of the
tries do to `gen`, statically. -/
structure GExt (g g' : Gen TM) : Prop where
  drop : g'.drop = false
  cond : g'.cond = g.cond
  bo : g.bo ≤ g'.bo
  blocks : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k

theorem GExt.refl {g : Gen TM} (hd : g.drop = false) : GExt g g := ⟨hd, rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem GExt.trans {g g1 g2 : Gen TM} (h1 : GExt g g1) (h2 : GExt g1 g2) : GExt g g2 :=
  ⟨h2.drop, h2.cond.trans h1.cond, Nat.le_trans h1.bo h2.bo,
    fun k hk => (h2.blocks k (Nat.lt_of_lt_of_le hk h1.bo)).trans (h1.blocks k hk)⟩

theorem GExt.emit {g : Gen TM} (hd : g.drop = false) (b : Blob) :
    GExt g { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } :=
  ⟨hd, rfl, Nat.le_succ _, fun k hk => by
    show HoonMap.get (HoonMap.put g.blocks g.bo b) k = _
    rw [HoonMap.get_put, ite_eq_right (Nat.ne_of_lt hk)]⟩

theorem GExt.re {g : Gen TM} (hd : g.drop = false) (n : Nat) : GExt g { g with re := n } :=
  ⟨hd, rfl, Nat.le_refl _, fun _ _ => rfl⟩

/-- The loop of `+mono-try-call`, statically. -/
theorem monoTryLoop_ext (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g g' : Gen TM) (o' : Nat),
    monoTryLoop fail ned r o g = some (o', g') → g.drop = false → GExt g g'
  | Need.none, r, o, g, g', o', h, hd => by
    have e : some (o, g) = some (o', g') := h
    cases e; exact GExt.refl hd
  | Need.lax _ _ _ _, r, o, g, g', o', h, hd => by simp [monoTryLoop, crashM] at h
  | Need.this rn, r, o, g, g', o', h, hd => by
    unfold monoTryLoop at h
    split at h
    · simp [crashM] at h
    · obtain ⟨_, e⟩ := emitC_at hd h; rw [e]; exact GExt.emit hd _
  | Need.pair hh t, r, o, g, g', o', h, hd => by
    unfold monoTryLoop at h
    obtain ⟨rt, ga, h1, h⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (rt, ga) := h1
    cases e1
    obtain ⟨rh, gb, h2, h⟩ := bindC_some h
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (rh, gb) := h2
    cases e2
    obtain ⟨ot, gc, h3, h⟩ := bindC_some h
    have d3 := monoTryLoop_ext fail t _ _ _ _ _ h3 hd
    obtain ⟨oh, gd, h4, h⟩ := bindC_some h
    have d4 := monoTryLoop_ext fail hh _ _ _ _ _ h4 d3.drop
    obtain ⟨os, ge, h5, h⟩ := bindC_some h
    obtain ⟨_, e5⟩ := emitC_at d4.drop h5
    subst e5
    obtain ⟨_, e6⟩ := emitC_at (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ }) d4.drop h
    subst e6
    exact ((((GExt.re hd (g.re + 1 + 1)).trans d3).trans d4).trans (GExt.emit d4.drop _)).trans
      (GExt.emit (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ }) d4.drop _)
  | Need.both rn hh t, r, o, g, g', o', h, hd => by
    unfold monoTryLoop at h
    obtain ⟨rt, ga, h1, h⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (rt, ga) := h1
    cases e1
    obtain ⟨rh, gb, h2, h⟩ := bindC_some h
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (rh, gb) := h2
    cases e2
    obtain ⟨ot, gc, h3, h⟩ := bindC_some h
    have d3 := monoTryLoop_ext fail t _ _ _ _ _ h3 hd
    obtain ⟨oh, gd, h4, h⟩ := bindC_some h
    have d4 := monoTryLoop_ext fail hh _ _ _ _ _ h4 d3.drop
    split at h
    · simp [crashM] at h
    · obtain ⟨os, ge, h5, h⟩ := bindC_some h
      obtain ⟨_, e5⟩ := emitC_at d4.drop h5
      subst e5
      obtain ⟨_, e6⟩ := emitC_at (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ }) d4.drop h
      subst e6
      exact ((((GExt.re hd (g.re + 1 + 1)).trans d3).trans d4).trans (GExt.emit d4.drop _)).trans
        (GExt.emit (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ }) d4.drop _)

/-- `+soft-try`, statically. -/
theorem softTry_ext {src : Nat} {ned : Need} {pre f nxt n : Nat} {g g' : Gen TM}
    (h : softTry src ned pre f nxt g = some (n, g')) (hd : g.drop = false) : GExt g g' := by
  unfold softTry at h
  obtain ⟨merge, g1, h1, h⟩ := bindC_some h
  obtain ⟨_, e1⟩ := emitC_at hd h1
  have x1 : GExt g g1 := by rw [e1]; exact GExt.emit hd _
  obtain ⟨tem, g2, h2, h⟩ := bindC_some h
  have h2' : liftS (needOrdAllocRegs (needToOrd ned)) ⟨g1, HoonMap.empty, HoonMap.empty⟩ =
      some (tem, ⟨g2, HoonMap.empty, HoonMap.empty⟩) := by
    unfold liftS; rw [h2]; rfl
  have e2 : g2 = { g1 with re := g2.re } := congrArg GenSf.g (alloc_rew h2').1
  have x2 : GExt g1 g2 := by rw [e2]; exact GExt.re x1.drop _
  obtain ⟨good, g3, h3, h⟩ := bindC_some h
  obtain ⟨_, e3⟩ := emitC_at x2.drop h3
  have x3 : GExt g2 g3 := by rw [e3]; exact GExt.emit x2.drop _
  obtain ⟨zer, g4, h4, h⟩ := bindC_some h
  have e4 : some (g3.re, { g3 with re := g3.re + 1 }) = some (zer, g4) := h4
  cases e4
  obtain ⟨one, g5, h5, h⟩ := bindC_some h
  have e5 : some (g3.re + 1, { g3 with re := g3.re + 1 + 1 }) = some (one, g5) := h5
  cases e5
  obtain ⟨bad, g6, h6, h⟩ := bindC_some h
  obtain ⟨_, e6⟩ := emitC_at (g := { g3 with re := g3.re + 1 + 1 }) x3.drop h6
  have x6 : GExt { g3 with re := g3.re + 1 + 1 } g6 := by
    rw [e6]; exact GExt.emit (g := { g3 with re := g3.re + 1 + 1 }) x3.drop _
  exact ((((x1.trans x2).trans x3).trans (GExt.re x3.drop _)).trans x6).trans
    (monoTryLoop_ext _ _ _ _ _ _ _ h x6.drop)

/-- The loop of `flag`, statically. -/
theorem softFlagLoop_ext (f0 : Nat) : ∀ (L : List (Nat × Nat × Need)) (F : List Nat) (nxt : Nat) (g g' : Gen TM)
    (r : Nat × Nat), softFlagLoop f0 L F nxt g = some (r, g') → g.drop = false → GExt g g'
  | [], F, nxt, g, g', r, h, hd => by
    have e : some ((nxt, f0), g) = some (r, g') := h
    cases e
    exact GExt.refl hd
  | _ :: _, [], nxt, g, g', r, h, _ => by
    have e : (Option.none : Option ((Nat × Nat) × Gen TM)) = some (r, g') := h
    cases e
  | (q, rr, ned) :: tops, fl :: fla, nxt, g, g', r, h, hd => by
    unfold softFlagLoop at h
    obtain ⟨n, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨fir', f'⟩, g2, h2, h⟩ := bindC_some h
    have e : some ((fir', fl), g2) = some (r, g') := h
    cases e
    have x1 := softTry_ext h1 hd
    exact x1.trans (softFlagLoop_ext f0 tops fla n g1 g' _ h2 x1.drop)


set_option maxHeartbeats 1600000 in
/-- **A tail call that `+soft-emit` closes with tries, up to `+soft-free`**: `+soft-cons` moves `re-gen` only,
the blocks `pes` (the jump to the subject version, at the old `bo-gen`) and `fail0` (the ops of `+soft-cons`,
at the next label) are emitted on a well formed state without the open calls, the walks of `+soft-cons` are
emitted in front of `fail0` (`WalksConc`: they give the block `fail` and the state `sP`), and the rest goes by
`+soft-free` on `sP`: `flag` where it says no, the tries behind `last` where it says yes. -/
theorem kind1_static {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit mine o e s.g = some ((), g')) (hk : e.kin = 1)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re) :
    ∃ bH wal kon rub g2 fail sP B bP,
      HoonMap.get s.g.blocks e.head = some bH ∧ bH.par = [] ∧ bH.fin = Termin.hop (jmp0 o) ∧
      HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ ∧
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
        some ((wal, kon, rub), g2) ∧
      g2 = { s.g with re := g2.re } ∧ g1.re ≤ g2.re ∧ rub < g2.re ∧ g2.re ≤ B ∧
      (∀ {σ : Type} (O : Oracle σ) (scry : Noun), BackAns O scry mine e.b (unproxy s.g.cond) rub bP) ∧
      StOK (emitS (emitS (rew (noSoft s) B) bP)
        ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩) ∧
      WalksConc wal (s.g.bo + 1) (emitS (emitS (rew (noSoft s) B) bP)
        ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩) sP fail ∧
      match softFreeF sP.g.blocks e.last
          ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten (softFuel sP.g.blocks) [o] [] with
      | none => False
      | some false => ∃ f, softFlag e (bH.body ++ (opsC ++ softMoves topsC)) (softTriesP topsC) (jmp0 o)
          (jmp0 e.plain) fail sP.g = some (f, g')
      | some true => (do
          let first ← (softTriesP topsC).foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) e.plain
          emir e.head ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩
          emir e.last ⟨[], [], Termin.hop (jmp0 first)⟩ : CM TM Unit) sP.g = some ((), g') := by
  obtain ⟨bH, wal, kon, rub, g2, hbH, hpH, hfH, hbL, hcons, hrest⟩ := softEmit_tries hok he hR hE hax hc hnt
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have CC := soft_cons (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy) _ _ _ _ _ _ _ _ _ hcons
  obtain ⟨hg2a, hre2, hwS, hwN, _⟩ := CC
  have hg2 : g2 = { s.g with re := g2.re } := by rw [hg2a, hg1]
  obtain ⟨_, hrub, hkon⟩ := softConsM_static _ _ _ _ _ _ _ _ _ hcons
    (fun r hr => Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hre1)
    (fun p hp => by
      obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      rw [← e1]
      exact hsrc t ht)
  unfold softEmitRest at hrest
  rw [ite_eq_right (by rw [hk]; decide), ite_eq_left hk] at hrest
  obtain ⟨pes, gp, hp1, hrest⟩ := bindC_some hrest
  have hd2 : g2.drop = false := by rw [hg2]; exact hok.nodrop
  obtain ⟨bP, B, hBre, ep, egp, hPpar, hPfin, hPreg, _⟩ := softBack_ans (σ := Unit) (u := unproxy s.g.cond) hp1 hd2 hrub
    (fun y hy => unproxy_ge hok (by omega))
  have hBA : ∀ {σ : Type} (O : Oracle σ) (scry : Noun), BackAns O scry mine e.b (unproxy s.g.cond) rub bP := by
    intro σ O scry
    obtain ⟨bP', B', _, _, egp', _, _, _, hA⟩ := softBack_ans (σ := σ) (u := unproxy s.g.cond) hp1 hd2 hrub
      (fun y hy => unproxy_ge hok (by omega))
    have e1 := congrArg (fun g : Gen TM => HoonMap.get g.blocks g2.bo) (egp.symm.trans egp')
    simp only [HoonMap.get_put, ite_eq_left] at e1
    rw [Option.some.inj e1]
    exact hA O scry
  subst ep
  have hok2 : StOK (rew (noSoft s) B) := StOK_rew (StOK_noSoft hok) (show s.g.re ≤ B by omega)
  have hokP1 : StOK (emitS (rew (noSoft s) B) bP) := by
    refine StOK_emit hok2 _ (fun t ht => ?_) (fun x hx => ?_) hPreg (fun t ht => ?_)
    · rw [hPfin] at ht; cases ht
    · simp only [Opt.blockDefs, hPpar, List.nil_append, List.mem_filterMap] at hx
      obtain ⟨p, hp, hd⟩ := hx
      exact hPreg x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, aliasDst_regs hd⟩))
    · rw [hPfin] at ht; cases ht
  have hokP : StOK (emitS (emitS (rew (noSoft s) B) bP)
      ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩) := by
    refine StOK_emit hokP1 _ (fun t ht => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun t ht => ?_)
    · simp only [finTargets, jmp0, List.mem_singleton] at ht
      subst ht
      exact Nat.lt_succ_self _
    · simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap] at hx
      obtain ⟨p, hp, hd⟩ := hx
      exact Nat.lt_of_lt_of_le (hkon p hp x (aliasDst_regs hd)) hBre
    · simp only [List.mem_append, List.mem_flatMap] at hx
      rcases hx with ⟨p, hp, hx⟩ | hx
      · exact Nat.lt_of_lt_of_le (hkon p hp x hx) hBre
      · simp [Opt.finRegs, jmp0, Opt.jmpRegs] at hx
    · exact HoonMap.get_empty t
  obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
  have hdp : gp.drop = false := by rw [egp]; exact hd2
  obtain ⟨ef, egf⟩ := emitC_at hdp hf1
  subst ef
  have ebo : g2.bo = s.g.bo := by rw [hg2]
  have egP : gf = (emitS (emitS (rew (noSoft s) B) bP)
      ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩).g := by
    rw [egf, egp]
    simp only [emitS, rew, noSoft, ebo]
    rw [hg2]
  have ebp : gp.bo = s.g.bo + 1 := by rw [egp, ebo]
  rw [ebp] at hrest
  obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
  rw [egP] at hw1
  have hW := walks_of_cons hok hwS hwN
    (fun a r hl => by
      obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem_pair hl))
      have := hsrc t ht
      have e2 : t.2.1 = r := congrArg Prod.snd e1
      omega)
    hre1 hokP rfl hBre (fun x => HoonMap.get_empty x)
    (show s.g.bo + 1 < s.g.bo + 1 + 1 from Nat.lt_succ_self _) hw1
  refine ⟨bH, wal, kon, rub, g2, fail, _, B, bP, hbH, hpH, hfH, hbL, hcons, hg2, hre2, hrub, hBre, hBA, hokP, hW, ?_⟩
  dsimp only at hrest ⊢
  obtain ⟨gg, gg', hget, hrest⟩ := bindC_some hrest
  have eget : some (gW, gW) = some (gg, gg') := hget
  cases eget
  cases hF : softFreeF gW.blocks e.last ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
      (softFuel gW.blocks) [o] [] with
  | none => rw [hF] at hrest; cases hrest
  | some bb =>
    rw [hF] at hrest
    cases bb with
    | false =>
      obtain ⟨f, g3, h3, h4⟩ := bindC_some hrest
      have e4 : some ((), g3) = some ((), g') := h4
      cases e4
      exact ⟨f, h3⟩
    | true => exact hrest

end Formalization.SkaModel.RunSpec
