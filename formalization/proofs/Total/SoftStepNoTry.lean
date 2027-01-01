import proofs.Total.SoftFold
import proofs.Total.SoftCutStatic
import proofs.Sound.Run.RunSoftEmitNoTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# One `softEmit` without a try

`softStep_notry`: the step `SoftStepN` (`SoftFold.lean`) for an open call with a recorded request whose cuts hand
on no cell (`softTriesP topsC = []`): `+soft-emit` puts the ops of `+soft-cut` and the moves into the registers of
the requests at the end of the head block and changes nothing else.  The view had the ops of the requests there
(`reqOne e`: a cell test of every source, a fill of every register of a need), so the path clauses pass by
`gInv_swap` (`GSwap.lean`) with the static spec of the cuts (`softCuts_static`, `SoftCutStatic.lean`).

Helpers: the reads of a renamed op (`reads_ren`, no injectivity asked), `RdOK` under a renaming, the moves of
`softMoves`, the registers of the view are below `re-gen` (`midView_lt`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.Opt (ReadAt)

variable {mine : Formalization.SkaModel.Rets}

/-! ## Reads under a renaming -/

theorem reads_sub {op : Pole} {r : Nat} (h : r ∈ aliasReads op) : r ∈ poleRegs op := by
  unfold aliasReads at h
  split at h
  · exact List.mem_of_mem_erase h
  · exact h

theorem erase_map (u : Nat → Nat) (d : Nat) : ∀ (l : List Nat) (r : Nat), r ∈ (l.map u).erase (u d) →
    ∃ x ∈ l.erase d, u x = r
  | [], r, h => by simp at h
  | a :: l, r, h => by
    by_cases had : a = d
    · subst had
      rw [List.map_cons, List.erase_cons_head] at h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      exact ⟨x, by rw [List.erase_cons_head]; exact hx, e⟩
    · have hne : ¬ (a == d) = true := by simpa using had
      by_cases hu : u a = u d
      · rw [List.map_cons, hu, List.erase_cons_head] at h
        obtain ⟨x, hx, e⟩ := List.mem_map.1 h
        by_cases hxd : x = d
        · exact ⟨a, by rw [List.erase_cons_tail hne]; exact List.mem_cons_self, by rw [hu, ← hxd, e]⟩
        · exact ⟨x, by
            rw [List.erase_cons_tail hne]
            exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxd).2 hx), e⟩
      · have hne' : ¬ (u a == u d) = true := by simpa using hu
        rw [List.map_cons, List.erase_cons_tail hne'] at h
        rcases List.mem_cons.1 h with e | h
        · exact ⟨a, by rw [List.erase_cons_tail hne]; exact List.mem_cons_self, e.symm⟩
        · obtain ⟨x, hx, e⟩ := erase_map u d l r h
          exact ⟨x, by rw [List.erase_cons_tail hne]; exact List.mem_cons_of_mem _ hx, e⟩

/-- A register that a renamed op reads is the name of a register that the op reads (the renaming need not be
one to one). -/
theorem reads_ren (u : Nat → Nat) {op : Pole} {r : Nat} (h : r ∈ aliasReads (renPole u op)) :
    ∃ x ∈ aliasReads op, r = u x := by
  unfold aliasReads at h
  rw [aliasDst_ren, poleRegs_ren] at h
  cases hd : aliasDst op with
  | none =>
    rw [hd] at h
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    exact ⟨x, by unfold aliasReads; rw [hd]; exact hx, e.symm⟩
  | some d =>
    rw [hd] at h
    obtain ⟨x, hx, e⟩ := erase_map u d _ r h
    exact ⟨x, by unfold aliasReads; rw [hd]; exact hx, e.symm⟩

theorem RdOK.ren (u : Nat → Nat) : ∀ {P : Nat → Prop} {l : List Pole}, RdOK P l →
    RdOK (fun r => ∃ x, P x ∧ r = u x) (l.map (renPole u))
  | _, [], _ => trivial
  | P, op :: rest, ⟨h1, h2⟩ => ⟨fun r hr => by
      obtain ⟨x, hx, e⟩ := reads_ren u hr
      exact ⟨x, h1 x hx, e⟩,
    RdOK.mono (fun r hr => by
      obtain ⟨x, hx, e⟩ := hr
      rcases hx with c | c
      · exact Or.inl ⟨x, c, e⟩
      · exact Or.inr (by rw [aliasDst_ren, c, e]; rfl)) (RdOK.ren u h2)⟩

theorem rdOK_of_all {P : Nat → Prop} : ∀ {l : List Pole}, (∀ op ∈ l, ∀ r ∈ aliasReads op, P r) → RdOK P l
  | [], _ => trivial
  | op :: rest, h => ⟨h op List.mem_cons_self,
      RdOK.mono (fun r hr => Or.inl hr) (rdOK_of_all fun op' ho => h op' (List.mem_cons_of_mem _ ho))⟩

/-! ## The moves -/

theorem softMoves_cons (a : Nat × Nat × Need) (rest : List (Nat × Nat × Need)) :
    softMoves (a :: rest) = softMoves rest ∨
      ∃ d, softMoves (a :: rest) = Pole.mov a.2.1 d :: softMoves rest ∧ a.2.1 ≠ d ∧ d ∈ flattenNeed a.2.2 := by
  obtain ⟨q, r, ned⟩ := a
  unfold softMoves
  rw [List.filterMap_cons]
  cases ned with
  | none => exact Or.inl rfl
  | lax _ _ _ _ => exact Or.inl rfl
  | pair _ _ => exact Or.inl rfl
  | this d =>
    by_cases hrd : r = d
    · left; simp [hrd]
    · right; exact ⟨d, by simp [hrd], hrd, List.mem_singleton.2 rfl⟩
  | both d _ _ =>
    by_cases hrd : r = d
    · left; simp [hrd]
    · right; exact ⟨d, by simp [hrd], hrd, List.mem_cons_self⟩

theorem softMoves_mem : ∀ {tops : List (Nat × Nat × Need)} {op : Pole}, op ∈ softMoves tops →
    ∃ t ∈ tops, ∃ d, op = Pole.mov t.2.1 d ∧ t.2.1 ≠ d ∧ d ∈ flattenNeed t.2.2
  | [], op, h => by simp [softMoves] at h
  | a :: rest, op, h => by
    rcases softMoves_cons a rest with e | ⟨d, e, hne, hd⟩
    · rw [e] at h
      obtain ⟨t, ht, r⟩ := softMoves_mem h
      exact ⟨t, List.mem_cons_of_mem _ ht, r⟩
    · rw [e] at h
      rcases List.mem_cons.1 h with h | h
      · exact ⟨a, List.mem_cons_self, d, h, hne, hd⟩
      · obtain ⟨t, ht, r⟩ := softMoves_mem h
        exact ⟨t, List.mem_cons_of_mem _ ht, r⟩

theorem softMoves_nd : ∀ (tops : List (Nat × Nat × Need)), (tops.flatMap fun t => flattenNeed t.2.2).Nodup →
    ((softMoves tops).filterMap aliasDst).Nodup
  | [], _ => by simp [softMoves]
  | a :: rest, h => by
    rw [List.flatMap_cons] at h
    have hr := softMoves_nd rest (List.nodup_append.1 h).2.1
    rcases softMoves_cons a rest with e | ⟨d, e, _, hd⟩
    · rw [e]; exact hr
    · rw [e, List.filterMap_cons]
      show (d :: (softMoves rest).filterMap aliasDst).Nodup
      refine List.nodup_cons.2 ⟨fun hm => ?_, hr⟩
      obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 hm
      obtain ⟨t, ht, d', e', _, hd'⟩ := softMoves_mem hop
      rw [e'] at hod
      have ed : d' = d := Option.some.inj hod
      rw [ed] at hd'
      exact (List.nodup_append.1 h).2.2 d hd d (List.mem_flatMap.2 ⟨t, ht, hd'⟩) rfl

/-! ## The registers of the view -/

theorem unproxy_lt {g : Comp.Gen TM} (hc : ∀ k e, HoonMap.get g.cond k = some e → k < g.re ∧ e.1 < g.re)
    {x : Nat} (hx : x < g.re) : unproxy g.cond x < g.re := by
  unfold unproxy
  cases e : HoonMap.get g.cond x with
  | none => exact hx
  | some v => exact (hc x v e).2

/-- **The registers of the view are below `re-gen`**, when those of the ops of `pre` are. -/
theorem midView_lt {g : Comp.Gen TM} {ent : Nat} {giv : List Nat} {pre : Nat → List Pole} (hM : MidN g ent giv pre)
    (hpre : ∀ k, ∀ op ∈ pre k, ∀ x ∈ poleRegs op, x < g.re) {k : Nat} {b : Blob}
    (hb : midView g ent giv pre k = some b) :
    (∀ r ∈ blockDefs b, r < g.re) ∧ ∀ i r, ReadAt b i r → r < g.re := by
  unfold midView at hb
  split at hb
  · cases hb
    refine ⟨fun r hr => ?_, fun i r hr => ?_⟩
    · rw [blockDefs_fill] at hr
      exact (hM.given.2.1 r hr).2
    · exact absurd hr (fun h => fill_noread h rfl)
  · cases hbk : HoonMap.get g.blocks k with
    | none => rw [hbk] at hb; cases hb
    | some b0 =>
      rw [hbk] at hb
      cases hb
      have hu : ∀ x, x < g.re → unproxy g.cond x < g.re := fun x hx => unproxy_lt hM.regs.2.2 hx
      have hbody : ∀ op ∈ b0.body ++ pre k, ∀ x ∈ poleRegs op, x < g.re := by
        intro op hop x hx
        rcases List.mem_append.1 hop with c | c
        · exact hM.regs.2.1 k b0 hbk x (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, c, hx⟩))
        · exact hpre k op c x hx
      refine ⟨fun r hr => ?_, fun i r hr => ?_⟩
      · have hr : r ∈ b0.par.map (unproxy g.cond) ++
            ((b0.body ++ pre k).map (renPole (unproxy g.cond))).filterMap aliasDst := hr
        rcases List.mem_append.1 hr with c | c
        · obtain ⟨x, hx, e⟩ := List.mem_map.1 c
          rw [← e]
          exact hu x (hM.regs.1 k b0 hbk x (List.mem_append_left _ hx))
        · rw [defs_ren] at c
          obtain ⟨x, hx, e⟩ := List.mem_map.1 c
          obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hx
          rw [← e]
          exact hu x (hbody op hop x (aliasDst_regs hd))
      · rcases readAt_inv hr with ⟨op, hop, hrd⟩ | ⟨_, hrf⟩
        · have hop : ((b0.body ++ pre k).map (renPole (unproxy g.cond)))[i]? = some op := hop
          rw [List.getElem?_map] at hop
          cases hg : (b0.body ++ pre k)[i]? with
          | none => rw [hg] at hop; cases hop
          | some op0 =>
            rw [hg] at hop
            cases hop
            obtain ⟨x, hx, e⟩ := reads_ren _ hrd
            rw [e]
            exact hu x (hbody op0 (List.mem_of_getElem? hg) x (reads_sub hx))
        · have hrf : r ∈ finRegs (renFin (unproxy g.cond) b0.fin) := hrf
          rw [finRegs_ren] at hrf
          obtain ⟨x, hx, e⟩ := List.mem_map.1 hrf
          rw [← e]
          exact hu x (hM.regs.2.1 k b0 hbk x (List.mem_append_right _ hx))

theorem reqOne_dsts (e : SoftCall) :
    (reqOne e).filterMap aliasDst = e.req.flatMap fun q => flattenNeed q.2.1 := by
  unfold reqOne
  rw [List.filterMap_append]
  have e1 : (e.req.map fun q => Pole.cel q.1).filterMap aliasDst = [] := by
    induction e.req with
    | nil => rfl
    | cons a l ih => exact ih
  have e2 : ∀ l : List (Nat × Need × Nat × Nat), (l.flatMap fun q => fillOps (flattenNeed q.2.1)).filterMap aliasDst =
      l.flatMap fun q => flattenNeed q.2.1 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, ih]
      congr 1
      have := blockDefs_fill (flattenNeed a.2.1) (Termin.hop ⟨[], 0⟩)
      exact this
  rw [e1, e2, List.nil_append]

/-- The registers of the ops of the requests of a state of the invariant are below `re-gen`. -/
theorem reqOps_lt {s : GenSf TM} (hok : StOK s) (hinj : HeadInj s.soft) (k : Nat) :
    ∀ op ∈ reqOps s.soft k, ∀ x ∈ poleRegs op, x < s.g.re := by
  intro op hop x hx
  by_cases hex : ∃ y e', HoonMap.get s.soft y = some e' ∧ e'.head = k
  · obtain ⟨y, e', hy, rfl⟩ := hex
    rw [reqOps_some hinj hy] at hop
    unfold reqOne at hop
    rcases List.mem_append.1 hop with c | c
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 c
      have hx : x ∈ [q.1] := hx
      rw [List.mem_singleton.1 hx]
      exact (hok.soft.req y e' hy q hq).1
    · obtain ⟨q, hq, c⟩ := List.mem_flatMap.1 c
      unfold fillOps at c
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 c
      have hx : x ∈ [r] := hx
      rw [List.mem_singleton.1 hx]
      exact (hok.soft.req y e' hy q hq).2 r hr
  · rw [reqOps_none fun y e' hy hh => hex ⟨y, e', hy, hh⟩] at hop
    exact absurd hop List.not_mem_nil

/-! ## The step -/

/-- **The registers of the ops of the cuts and of the moves of the tops**: sources of the requests, registers
of the needs cut, or made by the cuts. -/
theorem cuts_newRegs {B : Nat} {S : Nat → Prop} {N : List Nat} {g : Comp.Gen TM} {opsC : List Pole}
    {topsC : List (Nat × Nat × Need)} {got : SoftGot} (CS : CutsS B S N g opsC topsC got) {N0 : Nat}
    (hS : ∀ r, S r → r < N0) (hNl : ∀ r ∈ N, r < N0) :
    ∀ op ∈ opsC ++ softMoves topsC, ∀ x ∈ poleRegs op, x < N0 ∨ B ≤ x := by
  have hdC : ∀ d ∈ opsC.filterMap aliasDst, d < N0 ∨ B ≤ d := fun d hd =>
    (CS.dst d hd).elim (fun c => Or.inl (hNl d c)) (fun c => Or.inr c.1)
  have hdl : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst, d < N0 ∨ B ≤ d := by
    intro d hd
    rw [List.filterMap_append] at hd
    rcases List.mem_append.1 hd with c | c
    · exact hdC d c
    · obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 c
      obtain ⟨t, ht, d', e', _, hd'⟩ := softMoves_mem hop
      rw [e'] at hod
      have ed : d' = d := Option.some.inj hod
      rw [ed] at hd'
      exact Or.inl (hNl d (CS.topr t ht d hd').1)
  have wrd : RdOK S (opsC ++ softMoves topsC) := by
    refine RdOK.append CS.rd (rdOK_of_all fun op hop r hr => ?_)
    obtain ⟨t, ht, d, e', _, _⟩ := softMoves_mem hop
    rw [e'] at hr
    rw [reads_mov hr]
    exact (CS.tsrc t ht).imp id And.left
  intro op hop x hx
  rcases regs_cases hx with c | c
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
    rcases wrd.get i op x hi c with c' | c'
    · exact Or.inl (hS x c')
    · obtain ⟨y, hy, hyd⟩ := List.mem_filterMap.1 c'
      exact hdl x (List.mem_filterMap.2 ⟨y, List.mem_of_mem_take hy, hyd⟩)
  · exact hdl x (List.mem_filterMap.2 ⟨op, hop, c⟩)

set_option maxHeartbeats 3200000 in
/-- **One `softEmit` of an open call with a recorded request and no try.** -/
theorem softStep_notry {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hA : AllOK mine need s) (he : HoonMap.get s.soft o = some e) (hreq : e.req ≠ [])
    (hnt : ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
      softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1) →
      softTriesP topsC = [])
    (hM : MidN s.g ent giv (reqOps s.soft)) (hE : softEmit mine o e s.g = some ((), g')) :
    MidN g' ent giv (reqOps (HoonMap.del s.soft o)) ∧
      ∀ N0, N0 ≤ s.g.re → CallLt N0 e → Census s.g g' N0 (fun _ => False) := by
  have hok := hA.ok
  have hinj := headInj_of hA
  have hR := (hA.call o e he).req
  obtain ⟨bH, hbH, hpH, hfH⟩ := (hok.dom.shape o e he).head
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  unfold softEmit at hE
  rw [ite_eq_right hreq] at hE
  cases hax : softAxes e.ned 1 [] with
  | none => rw [hax] at hE; cases hE
  | some axs =>
    rw [hax] at hE
    obtain ⟨⟨opsC, topsC⟩, gc, hc, hE⟩ := bindC_some hE
    have hnt' := hnt axs opsC topsC gc hax hc
    dsimp only at hE
    split at hE
    · cases hE
    · obtain ⟨⟨hed, ht⟩, g1, hh, hE2⟩ := bindC_some hE
      clear hE
      have hs := hopOf_some hh
      have hb1 := hs.2.1
      have hg2 := hs.1
      clear hs
      subst hg2
      obtain ⟨⟨gotF, CS⟩, hle, hg1⟩ := softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
        e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
        (by simpa using hR.nodup)
        (fun x hx => by
          rw [List.nil_append] at hx
          obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
          exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
        (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
          hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc
      have hle : s.g.re ≤ g1.re := hle
      have hg1 : g1 = { s.g with re := g1.re } := hg1
      have hbl : g1.blocks = s.g.blocks := by have := congrArg Comp.Gen.blocks hg1; exact this
      have hcd : g1.cond = s.g.cond := by have := congrArg Comp.Gen.cond hg1; exact this
      have hdr : g1.drop = false := by have := congrArg Comp.Gen.drop hg1; exact this.trans hM.live
      have hE' : some ((), if g1.drop then g1 else { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (hed.body ++ (opsC ++ softMoves topsC)) hed.fin) }) = some ((), g') := hE2
      rw [ite_eq_right (by rw [hdr]; exact Bool.false_ne_true)] at hE'
      cases hE'
      rw [hbl, hbH] at hb1
      cases hb1
      -- the needs cut are the needs of the requests
      have hNmem : ∀ {x : Nat}, x ∈ ([] : List Nat) ++ (e.req.reverse.flatMap fun q => flattenNeed q.2.1) ↔
          ∃ q ∈ e.req, x ∈ flattenNeed q.2.1 := by
        intro x
        rw [List.nil_append, List.mem_flatMap]
        constructor
        · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.1 hq, hx⟩
        · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.2 hq, hx⟩
      -- the ops put at the end of the head block
      have wdst : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst,
          (∃ q ∈ e.req, d ∈ flattenNeed q.2.1) ∨ (s.g.re ≤ d ∧ d < g1.re) := by
        intro d hd
        rw [List.filterMap_append] at hd
        rcases List.mem_append.1 hd with c | c
        · exact (CS.dst d c).imp (fun h => hNmem.1 h) id
        · obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 c
          obtain ⟨t, ht, d', e', _, hd'⟩ := softMoves_mem hop
          rw [e'] at hod
          have ed : d' = d := Option.some.inj hod
          rw [ed] at hd'
          exact Or.inl (hNmem.1 (CS.topr t ht d hd').1)
      have wnd : ((opsC ++ softMoves topsC).filterMap aliasDst).Nodup := by
        rw [List.filterMap_append]
        refine nodup_app CS.nd (softMoves_nd topsC CS.topnd) fun a ha hb => ?_
        obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 hb
        obtain ⟨t, ht, d', e', _, hd'⟩ := softMoves_mem hop
        rw [e'] at hod
        have ed : d' = a := Option.some.inj hod
        rw [ed] at hd'
        exact (CS.topr t ht a hd').2 ha
      have wcov : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, r ∈ (opsC ++ softMoves topsC).filterMap aliasDst := by
        intro q hq r hr
        rw [List.filterMap_append]
        rcases CS.cov r (hNmem.2 ⟨q, hq, hr⟩) with c | ⟨t, ht, c⟩
        · exact List.mem_append_left _ c
        · refine List.mem_append_right _ ?_
          obtain ⟨nd, sr, ned'⟩ := t
          have hsr : ∀ d, d ∈ flattenNeed ned' → sr ≠ d := by
            intro d hd hsd
            rcases CS.tsrc _ ht with ⟨q', hq', e'⟩ | c'
            · obtain ⟨q2, hq2, hd2⟩ := hNmem.1 (CS.topr _ ht d hd).1
              exact hsrcN q' hq' q2 hq2 (by rw [← e', hsd]; exact hd2)
            · exact (CS.topr _ ht d hd).2 (by rw [← hsd]; exact c'.1)
          cases ned' with
          | none => exact absurd c List.not_mem_nil
          | lax a b c' d => exact absurd rfl (CS.topk _ ht a b c' d)
          | this d =>
            have hrd : r = d := List.mem_singleton.1 c
            subst hrd
            refine List.mem_filterMap.2 ⟨Pole.mov sr r, ?_, rfl⟩
            unfold softMoves
            exact List.mem_filterMap.2 ⟨_, ht, by simp [hsr r c]⟩
          | pair h t' =>
            have : (nd, sr, Need.pair h t') ∈ softTriesP topsC := List.mem_filterMap.2 ⟨_, ht, rfl⟩
            rw [hnt'] at this
            exact absurd this List.not_mem_nil
          | both d h t' =>
            have : (nd, sr, Need.pair h t') ∈ softTriesP topsC := List.mem_filterMap.2 ⟨_, ht, rfl⟩
            rw [hnt'] at this
            exact absurd this List.not_mem_nil
      have wrd : RdOK (fun r => ∃ q ∈ e.req, r = q.1) (opsC ++ softMoves topsC) := by
        refine RdOK.append CS.rd (rdOK_of_all fun op hop r hr => ?_)
        obtain ⟨t, ht, d, e', _, _⟩ := softMoves_mem hop
        rw [e'] at hr
        rw [reads_mov hr]
        exact (CS.tsrc t ht).imp id And.left
      have wreg : ∀ op ∈ opsC ++ softMoves topsC, ∀ x ∈ poleRegs op, x < g1.re := by
        intro op hop x hx
        have hdlt : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst, d < g1.re := by
          intro d hd
          rcases wdst d hd with ⟨q, hq, c⟩ | c
          · have := (hsreq q hq).2 d c; omega
          · exact c.2
        rcases regs_cases hx with c | c
        · obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
          rcases wrd.get i op x hi c with ⟨q, hq, e'⟩ | c'
          · have := (hsreq q hq).1; omega
          · obtain ⟨y, hy, hyd⟩ := List.mem_filterMap.1 c'
            exact hdlt x (List.mem_filterMap.2 ⟨y, List.mem_of_mem_take hy, hyd⟩)
        · exact hdlt x (List.mem_filterMap.2 ⟨op, hop, c⟩)
      have ufix : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst, unproxy s.g.cond d = d := by
        intro d hd
        rcases wdst d hd with ⟨q, hq, c⟩ | c
        · exact unproxy_fix (hR.nprox q hq d c)
        · exact unproxy_ge hok c.1
      have wnp : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst, HoonMap.get s.g.cond d = none := by
        intro d hd
        rcases wdst d hd with ⟨q, hq, c⟩ | c
        · exact hR.nprox q hq d c
        · cases hcn : HoonMap.get s.g.cond d with
          | none => rfl
          | some v => have := (hM.regs.2.2 d v hcn).1; omega
      -- the blocks behind
      have hget : ∀ k, HoonMap.get (HoonMap.put g1.blocks e.head
          (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k =
          if k = e.head then some (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)
          else HoonMap.get s.g.blocks k := by
        intro k
        rw [HoonMap.get_put, hbl]
      have hcase : ∀ k b, HoonMap.get (HoonMap.put g1.blocks e.head
          (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k = some b →
          (k = e.head ∧ b = Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) ∨
          (k ≠ e.head ∧ HoonMap.get s.g.blocks k = some b) := by
        intro k b hb
        rw [hget] at hb
        split at hb
        · rename_i hk
          exact Or.inl ⟨hk, (Option.some.inj hb).symm⟩
        · rename_i hk
          exact Or.inr ⟨hk, hb⟩
      -- an old block with the same end and parameters
      have hold : ∀ k b, HoonMap.get (HoonMap.put g1.blocks e.head
          (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k = some b →
          ∃ b0, HoonMap.get s.g.blocks k = some b0 ∧ b0.fin = b.fin ∧ b0.par = b.par := by
        intro k b hb
        rcases hcase k b hb with ⟨hk, hbe⟩ | ⟨_, hb0⟩
        · exact ⟨bH, by rw [hk]; exact hbH, by rw [hbe], by rw [hbe]; exact hpH⟩
        · exact ⟨b, hb0, rfl, rfl⟩
      have hdel : ∀ k, reqOps (HoonMap.del s.soft o) k = if k = e.head then [] else reqOps s.soft k :=
        fun k => reqOps_del hinj he k
      -- the census (second conclusion): the head block gains the ops of the cuts and the moves, whose registers
      -- are sources or needs of the requests (below `N0`) or made by the cuts; every end and parameter stays
      have hcen : ∀ N0, N0 ≤ s.g.re → CallLt N0 e → Census s.g
          { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) }
          N0 (fun _ => False) := by
        intro N0 hN hC
        have hdl : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst, d < N0 ∨ s.g.re ≤ d := by
          intro d hd
          rcases wdst d hd with ⟨q, hq, c⟩ | c
          · exact Or.inl ((hC.2.2 q hq).2 d c)
          · exact Or.inr c.1
        have hnew : ∀ op ∈ opsC ++ softMoves topsC, ∀ x ∈ poleRegs op, x < N0 ∨ s.g.re ≤ x := by
          intro op hop x hx
          rcases regs_cases hx with c | c
          · obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
            rcases wrd.get i op x hi c with ⟨q, hq, e'⟩ | c'
            · left
              rw [e']
              exact (hC.2.2 q hq).1
            · obtain ⟨y, hy, hyd⟩ := List.mem_filterMap.1 c'
              exact hdl x (List.mem_filterMap.2 ⟨y, List.mem_of_mem_take hy, hyd⟩)
          · exact hdl x (List.mem_filterMap.2 ⟨op, hop, c⟩)
        refine ⟨hle, hcd, fun _ h => h.elim, ?_, ?_, ?_, ?_, ?_⟩
        · -- keep
          intro k b0 hb0
          show ∃ b, HoonMap.get (HoonMap.put g1.blocks e.head
            (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k = some b ∧ b.par = b0.par
          rw [hget]
          by_cases hk : k = e.head
          · rw [ite_eq_left hk]
            rw [hk, hbH] at hb0
            cases hb0
            exact ⟨_, rfl, hpH.symm⟩
          · rw [ite_eq_right hk]
            exact ⟨b0, hb0, rfl⟩
        · -- ops
          intro k b p hb hp
          rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
          · rw [hbe] at hp
            rcases List.mem_append.1 hp with c | c
            · exact Or.inl ⟨e.head, bH, hbH, c⟩
            · exact Or.inr (cenNew_of_regs (hnew p c))
          · exact Or.inl ⟨k, b, hb0, hp⟩
        · -- fin
          intro k b r hb hr
          obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
          exact Or.inl ⟨k, b0, hb0, by rw [hfin]; exact hr⟩
        · -- arg
          intro k b j r hb hj hr
          obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
          exact Or.inl ⟨k, b0, j, hb0, by rw [hfin]; exact hj, hr⟩
        · -- non
          intro k b j hb hj _
          obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
          exact Or.inl ⟨k, b0, hb0, by rw [hfin]; exact hj⟩
      refine ⟨?_, hcen⟩
      refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨hM.given.1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hdr, ?_, ?_, ?_, ?_, ?_⟩
      rotate_right 2
      · -- psrc
        intro k op r z bz hop hr hf hz
        rw [hdel] at hop
        split at hop
        · cases hop
        · have hsame := midView_same (o := ent) (giv := giv) (pre := reqOps s.soft)
            (pre' := reqOps (HoonMap.del s.soft o)) (g := s.g)
            (g' := { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) })
            hcd hold
          obtain ⟨bz0, hz0, _, hpz⟩ := hsame z bz hz
          rw [← hpz]
          have hr : r ∈ aliasReads (renPole (unproxy g1.cond) op) := hr
          rw [hcd] at hr
          exact hM.psrc k op r z bz0 hop hr
            (gFrom_same (fun k b' hb' => by
              obtain ⟨b0, hb0, hfin, _⟩ := hsame k b' hb'
              exact ⟨b0, hb0, hfin⟩) hf) hz0
      · -- rsrc
        intro k k' op r hop hr
        show unproxy g1.cond r ∉ _
        rw [hcd]
        rw [hdel] at hop ⊢
        split at hop
        · cases hop
        · split
          · exact List.not_mem_nil
          · exact hM.rsrc k k' op r hop hr
      · -- par
        intro k b hb
        rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
        · rw [hbe]; exact List.nodup_nil
        · exact hM.par k b hb0
      · -- two
        intro k b j hb htw hj
        obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
        exact hM.two k b0 j hb0 (by rw [hfin]; exact htw) (by rw [hfin]; exact hj)
      · -- arity
        intro k b j b2 hb hj hb2
        obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
        obtain ⟨b20, hb20, _, hpar⟩ := hold j.there b2 hb2
        rw [← hpar]
        exact hM.arity k b0 j b20 hb0 (by rw [hfin]; exact hj) hb20
      · -- proxy, the definitions
        intro k b hb r hr
        show HoonMap.get g1.cond r = none
        rw [hcd]
        rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
        · rw [hbe] at hr
          have hr : r ∈ ([] : List Nat) ++ (bH.body ++ (opsC ++ softMoves topsC)).filterMap aliasDst := hr
          rw [List.nil_append, List.filterMap_append] at hr
          rcases List.mem_append.1 hr with c | c
          · exact hM.proxy.1 e.head bH hbH r (List.mem_append_right _ c)
          · exact wnp r c
        · exact hM.proxy.1 k b hb0 r hr
      · -- proxy, the bases
        intro k e' hk
        have hk : HoonMap.get g1.cond k = some e' := hk
        show HoonMap.get g1.cond e'.1 = none
        rw [hcd] at hk ⊢
        exact hM.proxy.2 k e' hk
      · -- given, below re-gen
        intro r hr
        have := hM.given.2.1 r hr
        refine ⟨by show HoonMap.get g1.cond r = none; rw [hcd]; exact this.1, ?_⟩
        show r < g1.re
        omega
      · -- given, no block defines one
        intro r hr k b hb hd
        rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
        · rw [hbe] at hd
          have hd : r ∈ ([] : List Nat) ++ (bH.body ++ (opsC ++ softMoves topsC)).filterMap aliasDst := hd
          rw [List.nil_append, List.filterMap_append] at hd
          rcases List.mem_append.1 hd with c | c
          · exact hM.given.2.2 r hr e.head bH hbH (List.mem_append_right _ c)
          · rcases wdst r c with ⟨q, hq, c'⟩ | c'
            · refine hM.gpre r hr e.head ?_
              rw [reqOps_some hinj he, reqOne_dsts]
              exact List.mem_flatMap.2 ⟨q, hq, c'⟩
            · have := (hM.given.2.1 r hr).2; omega
        · exact hM.given.2.2 r hr k b hb0 hd
      · -- ent
        obtain ⟨b, hb, hp⟩ := hM.ent
        by_cases hk : ent = e.head
        · exact ⟨_, by rw [hget, ite_eq_left hk], rfl⟩
        · exact ⟨b, by rw [hget, ite_eq_right hk]; exact hb, hp⟩
      · -- regs, the definitions
        intro k b hb x hx
        show x < g1.re
        rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
        · rw [hbe] at hx
          have hx : x ∈ ([] : List Nat) ++ (([] : List Nat) ++
              (bH.body ++ (opsC ++ softMoves topsC)).filterMap aliasDst) := hx
          rw [List.nil_append, List.nil_append, List.filterMap_append] at hx
          rcases List.mem_append.1 hx with c | c
          · have := hM.regs.1 e.head bH hbH x (List.mem_append_right _ (List.mem_append_right _ c)); omega
          · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
            exact wreg op hop x (aliasDst_regs hd)
        · have := hM.regs.1 k b hb0 x hx; omega
      · -- regs, the registers named
        intro k b hb x hx
        show x < g1.re
        rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
        · rw [hbe] at hx
          have hx : x ∈ (bH.body ++ (opsC ++ softMoves topsC)).flatMap poleRegs ++ finRegs bH.fin := hx
          rw [List.flatMap_append] at hx
          rcases List.mem_append.1 hx with c | c
          · rcases List.mem_append.1 c with c | c
            · have := hM.regs.2.1 e.head bH hbH x (List.mem_append_left _ c); omega
            · obtain ⟨op, hop, hxo⟩ := List.mem_flatMap.1 c
              exact wreg op hop x hxo
          · have := hM.regs.2.1 e.head bH hbH x (List.mem_append_right _ c); omega
        · have := hM.regs.2.1 k b hb0 x hx; omega
      · -- regs, cond
        intro k e' hk
        have hk : HoonMap.get g1.cond k = some e' := hk
        rw [hcd] at hk
        have := hM.regs.2.2 k e' hk
        show k < g1.re ∧ e'.1 < g1.re
        omega
      · -- args
        intro k b j r hb hj hr k'
        obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
        show unproxy g1.cond r ∉ _
        rw [hcd, hdel]
        split
        · exact List.not_mem_nil
        · exact hM.args k b0 j r hb0 (by rw [hfin]; exact hj) hr k'
      · -- gpre
        intro r hr k
        rw [hdel]
        split
        · exact List.not_mem_nil
        · exact hM.gpre r hr k
      · -- view
        have hvoth : ∀ k, k ≠ e.head →
            midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
              (reqOps (HoonMap.del s.soft o)) k = midView s.g ent giv (reqOps s.soft) k := by
          intro k hk
          unfold midView
          by_cases h0 : k = 0
          · rw [ite_eq_left h0, ite_eq_left h0]
          · rw [ite_eq_right h0, ite_eq_right h0]
            show (HoonMap.get (HoonMap.put g1.blocks e.head _) k).map _ = _
            rw [hget, ite_eq_right hk, hdel, ite_eq_right hk, hcd]
        by_cases h0 : e.head = 0
        · have : midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
              (reqOps (HoonMap.del s.soft o)) = midView s.g ent giv (reqOps s.soft) := by
            funext k
            by_cases hk : k = e.head
            · unfold midView
              rw [ite_eq_left (hk.trans h0), ite_eq_left (hk.trans h0)]
            · exact hvoth k hk
          rw [this]
          exact hM.view
        · refine gInv_swap (h := e.head) (par := []) (body := bH.body.map (renPole (unproxy s.g.cond)))
            (A := (reqOne e).map (renPole (unproxy s.g.cond)))
            (B := (opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)))
            (fin := renFin (unproxy s.g.cond) bH.fin) hM.view ?_ ?_ hvoth ?_ ?_ ?_ ?_
          · unfold midView
            rw [ite_eq_right h0, hbH, reqOps_some hinj he]
            simp only [Option.map_some, hpH, List.map_nil, List.map_append]
          · unfold midView
            rw [ite_eq_right h0]
            show (HoonMap.get (HoonMap.put g1.blocks e.head _) e.head).map _ = _
            rw [hget, ite_eq_left rfl, hdel, ite_eq_left rfl, hcd]
            simp only [Option.map_some, List.map_nil, List.map_append, List.append_nil]
          · -- hsub
            intro r hr
            rw [defs_ren, reqOne_dsts] at hr
            rw [defs_ren]
            obtain ⟨x, hx, e'⟩ := List.mem_map.1 hr
            obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
            exact List.mem_map.2 ⟨x, wcov q hq x hxq, e'⟩
          · -- hnd
            rw [defs_ren]
            have : ((opsC ++ softMoves topsC).filterMap aliasDst).map (unproxy s.g.cond) =
                (opsC ++ softMoves topsC).filterMap aliasDst := by
              conv => rhs; rw [← List.map_id ((opsC ++ softMoves topsC).filterMap aliasDst)]
              exact List.map_congr_left fun d hd => ufix d hd
            rw [this]
            exact wnd
          · -- hnew
            intro r hr hnA
            rw [defs_ren] at hr
            obtain ⟨d, hd, e'⟩ := List.mem_map.1 hr
            rw [ufix d hd] at e'
            subst e'
            have hge : s.g.re ≤ d := by
              rcases wdst d hd with ⟨q, hq, c⟩ | c
              · refine absurd ?_ hnA
                rw [defs_ren, reqOne_dsts]
                exact List.mem_map.2 ⟨d, List.mem_flatMap.2 ⟨q, hq, c⟩, unproxy_fix (hR.nprox q hq d c)⟩
              · exact c.1
            refine ⟨fun hdf => ?_, fun k b i hb hrd => ?_⟩
            · obtain ⟨k, b, hb, hdb⟩ := hdf
              have := (midView_lt hM (reqOps_lt hok hinj) hb).1 d hdb
              omega
            · have := (midView_lt hM (reqOps_lt hok hinj) hb).2 i d hrd
              omega
          · -- hread
            intro i op r hop hr
            rcases (wrd.ren (unproxy s.g.cond)).get i op r hop hr with ⟨x, ⟨q, hq, e1⟩, e2⟩ | c
            · right
              subst e1
              subst e2
              refine ⟨fun hB => ?_, ?_⟩
              · rw [defs_ren] at hB
                obtain ⟨d, hd, e'⟩ := List.mem_map.1 hB
                rw [ufix d hd] at e'
                rcases wdst d hd with ⟨q', hq', c⟩ | c
                · exact hR.src q hq q' hq' (by rw [← e']; exact c)
                · have := unproxy_lt hM.regs.2.2 (hsreq q hq).1
                  omega
              · have hmem : renPole (unproxy s.g.cond) (Pole.cel q.1) ∈
                    (reqOne e).map (renPole (unproxy s.g.cond)) :=
                  List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
                obtain ⟨i', hi'⟩ := List.getElem?_of_mem hmem
                refine ⟨i', _, hi', ?_⟩
                show unproxy s.g.cond q.1 ∈ [unproxy s.g.cond q.1]
                exact List.mem_singleton.2 rfl
            · exact Or.inl c

end Formalization.SkaModel.Total
