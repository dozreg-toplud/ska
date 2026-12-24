import lemmas.Total.SoftStepCut
import lemmas.Opt.CelCutLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cuts of one `+soft-emit` keep the cell guard (track OPT, run one; (CEL), emitter (E2))

`+soft-emit` puts the ops of its cuts and the moves of its tops at the end of the head block of the call.  The
state behind them is the one of the totality track's `softStep_cut` (`lemmas/Total/SoftStepCut.lean`).

* `nodup_of_flatMap`: the lists of a `flatMap` without a repeat have none.
* **`softCut_step_cel`**: at a state of `AllOK` and `MidN`, the state behind the cuts of an open call has
  `CelLocal` of the view through `unproxy` when the state in front has it.
* `softEmit_noreq`, `softStep_noreq_cel`: a call without a recorded request: `softEmit` changes nothing.
* **`softStep_notry_cel`**: one `softEmit` of an open call with a recorded request and no try keeps `CelLocal` of
  the view through `unproxy` (the second conclusion of the step, beside the totality track's `softStep_notry`).

No hypothesis beside those of the totality track's step (`AllOK`, `MidN`, the result of `softCutsM`).  The law
`softCuts_cel` asks that no register of a need is in the set of registers known to hold a cell; it is used from
the set behind the old body without those registers, and the checker is monotone in its set (`SplitsIn.mono`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

theorem nodup_of_flatMap {α β : Type} (f : α → List β) : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ x ∈ l, (f x).Nodup
  | [], _, x, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact (List.nodup_append.1 h).1
    · exact nodup_of_flatMap f (List.nodup_append.1 h).2.1 x hx

set_option maxHeartbeats 1600000 in
/-- **The ops of the cuts of one `softEmit` pass the checker** from the set behind the old body of the head
block, seen through `unproxy`. -/
theorem softCut_step_splits {need : Bell → Option NeedOrd} {s : GenSf TM} {ent0 : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} (hA : AllOK need s) (he : HoonMap.get s.soft o = some e)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Comp.Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    {bH : Blob} (hbH : HoonMap.get s.g.blocks e.head = some bH)
    (hM : MidN s.g ent0 giv (reqOps s.soft)) :
    SplitsIn (celAfter (fun _ => False) (bH.body.map (renPole (unproxy s.g.cond))))
      ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) := by
  have hok := hA.ok
  have hR := (hA.call o e he).req
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  have hu : ∀ v, s.g.re ≤ v → unproxy s.g.cond v = v := by
    intro v hv
    cases hg : HoonMap.get s.g.cond v with
    | none => exact unproxy_fix hg
    | some w => have := (hM.regs.2.2 v w hg).1; omega
  have hS := (softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
    e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
    (by simpa using hR.nodup)
    (fun x hx => by
      rw [List.nil_append] at hx
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
    (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
      hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc).2
  -- the set behind the old body
  have hC0 : ∀ v, celAfter (fun _ => False) (bH.body.map (renPole (unproxy s.g.cond))) v → v < s.g.re := by
    intro v hv
    rcases celAfter_mem hv with c | c
    · exact c.elim
    · obtain ⟨p, hp, ep⟩ := List.mem_map.1 c
      cases p <;> simp [renPole] at ep
      rename_i x
      rw [← ep]
      refine unproxy_lt hM.regs.2.2 ((hM.regs.2.1 e.head bH hbH) x (List.mem_append_left _ ?_))
      exact List.mem_flatMap.2 ⟨_, hp, by simp [poleRegs]⟩
  -- the law is used from the set behind the old body without the registers of the needs: the checker is
  -- monotone in its set, so nothing is asked of the old body
  have hSpl : SplitsIn (celAfter (fun _ => False) (bH.body.map (renPole (unproxy s.g.cond))))
      (opsC.map (renPole (unproxy s.g.cond))) := by
    refine SplitsIn.mono (C := fun v => celAfter (fun _ => False) (bH.body.map (renPole (unproxy s.g.cond))) v ∧
      ∀ q ∈ e.req, ∀ x ∈ flattenNeed q.2.1, v ≠ x) (fun v hv => hv.1) ?_
    exact softCuts_cel hu axs e.sur e.b.less _ e.req.reverse [] [] ([], []) s.g ((opsC, topsC), g1) rfl
      (Nat.le_refl _)
      (fun q hq => by
        have hq' := List.mem_reverse.1 hq
        refine ⟨nodup_of_flatMap _ hR.nodup q hq, hsrcN q hq' q hq', unproxy_lt hM.regs.2.2 (hsreq q hq').1,
          fun x hx => ⟨(hsreq q hq').2 x hx, ?_, fun hv => ?_⟩⟩
        · rw [unproxy_fix (hR.nprox q hq' x hx)]; exact (hsreq q hq').2 x hx
        · rw [unproxy_fix (hR.nprox q hq' x hx)] at hv
          have hv' : celAfter (fun _ => False) (bH.body.map (renPole (unproxy s.g.cond))) x ∧
            ∀ q ∈ e.req, ∀ x' ∈ flattenNeed q.2.1, x ≠ x' := hv
          exact hv'.2 q hq' x hx rfl)
      (fun q hq q' hq' x hx ex => by
        rw [unproxy_fix (hR.nprox q (List.mem_reverse.1 hq) x hx)] at ex
        exact hR.src q' (List.mem_reverse.1 hq') q (List.mem_reverse.1 hq) (ex ▸ hx))
      (fun key v hv => by simp at hv) (fun v hv => hC0 v hv.1) (fun e' he' => absurd he' List.not_mem_nil)
      trivial hc
  rw [List.map_append, splitsIn_append]
  refine ⟨hSpl, splitsIn_nosplit fun p hp => ?_⟩
  obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hp
  obtain ⟨t, ht, d, e', _, _⟩ := softMoves_mem hop
  rw [e']; rfl

set_option maxHeartbeats 1600000 in
/-- **The cuts of one `softEmit` keep the cell guard** (local form, on the view through `unproxy`). -/
theorem softCut_step_cel {need : Bell → Option NeedOrd} {s : GenSf TM} {ent0 : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} (hA : AllOK need s) (he : HoonMap.get s.soft o = some e)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Comp.Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    {bH : Blob} (hbH : HoonMap.get s.g.blocks e.head = some bH)
    (hM : MidN s.g ent0 giv (reqOps s.soft))
    {ent : Nat} (hL : CelLocal (renView s.g.blocks (unproxy s.g.cond)) ent) :
    CelLocal (renView (HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin))
      (unproxy g1.cond)) ent := by
  have hok := hA.ok
  have hR := (hA.call o e he).req
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  have hS := (softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
    e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
    (by simpa using hR.nodup)
    (fun x hx => by
      rw [List.nil_append] at hx
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
    (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
      hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc).2
  have hg1 : g1 = { s.g with re := g1.re } := hS.2
  have hbl : g1.blocks = s.g.blocks := by have := congrArg Comp.Gen.blocks hg1; exact this
  have hcd : g1.cond = s.g.cond := by have := congrArg Comp.Gen.cond hg1; exact this
  have hops : SplitsIn (celAfter (fun _ => False) (renBlob (unproxy s.g.cond) bH).body)
      ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) := softCut_step_splits hA he hc hbH hM
  rw [hcd, hbl]
  refine celLocal_tail (o := e.head) (b := renBlob (unproxy s.g.cond) bH)
    (b' := renBlob (unproxy s.g.cond) (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) hL ?_ ?_ ?_ ?_ rfl
    (fun x hx => absurd hx List.not_mem_nil) hops
  · unfold renView; rw [hbH]; rfl
  · unfold renView; simp [HoonMap.get_put]
  · intro k hk
    unfold renView; simp [HoonMap.get_put, hk]
  · show (bH.body ++ (opsC ++ softMoves topsC)).map (renPole (unproxy s.g.cond)) = _
    rw [List.map_append]; rfl

set_option maxHeartbeats 3200000 in
/-- **One `softEmit` of an open call with a recorded request and no try keeps the cell guard** (the second
conclusion of the step, beside the totality track's `softStep_notry`). -/
theorem softStep_notry_cel {need : Bell → Option NeedOrd} {s : GenSf TM} {ent0 : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hA : AllOK need s) (he : HoonMap.get s.soft o = some e) (hreq : e.req ≠ [])
    (hnt : ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
      softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1) →
      softTriesP topsC = [])
    (hM : MidN s.g ent0 giv (reqOps s.soft)) (hE : softEmit o e s.g = some ((), g'))
    {ent : Nat} (hL : CelLocal (renView s.g.blocks (unproxy s.g.cond)) ent) :
    CelLocal (renView g'.blocks (unproxy g'.cond)) ent := by
  have hok := hA.ok
  have hR := (hA.call o e he).req
  obtain ⟨bH, hbH, hpH, hfH⟩ := (hok.dom.shape o e he).head
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  unfold softEmit at hE
  rw [if_neg hreq] at hE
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
      have hs := Total.hopOf_some hh
      have hb1 := hs.2.1
      have hg2 := hs.1
      clear hs
      subst hg2
      have hS := (softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
        e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
        (by simpa using hR.nodup)
        (fun x hx => by
          rw [List.nil_append] at hx
          obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
          exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
        (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
          hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc).2
      have hg1 : g1 = { s.g with re := g1.re } := hS.2
      have hbl : g1.blocks = s.g.blocks := by have := congrArg Comp.Gen.blocks hg1; exact this
      have hdr : g1.drop = false := by have := congrArg Comp.Gen.drop hg1; exact this.trans hM.live
      have hE' : some ((), if g1.drop then g1 else { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (hed.body ++ (opsC ++ softMoves topsC)) hed.fin) }) = some ((), g') := hE2
      rw [if_neg (by rw [hdr]; exact Bool.false_ne_true)] at hE'
      cases hE'
      rw [hbl, hbH] at hb1
      cases hb1
      exact softCut_step_cel hA he hc hbH hM hL

/-- One `softEmit` of an open call without a recorded request changes nothing. -/
theorem softEmit_noreq {o : Nat} {e : SoftCall} {g g' : Comp.Gen TM} (hreq : e.req = [])
    (hE : softEmit o e g = some ((), g')) : g' = g := by
  unfold softEmit at hE
  rw [if_pos hreq] at hE
  have hE' : some ((), g) = some ((), g') := hE
  cases hE'
  rfl

/-- One `softEmit` of an open call without a recorded request keeps the cell guard. -/
theorem softStep_noreq_cel {o : Nat} {e : SoftCall} {g g' : Comp.Gen TM} (hreq : e.req = [])
    (hE : softEmit o e g = some ((), g')) {ent : Nat} (hL : CelLocal (renView g.blocks (unproxy g.cond)) ent) :
    CelLocal (renView g'.blocks (unproxy g'.cond)) ent := by
  rw [softEmit_noreq hreq hE]; exact hL

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.softCut_step_splits
#check @Formalization.SkaModel.Opt.softCut_step_cel
#print axioms Formalization.SkaModel.Opt.softCut_step_cel
#check @Formalization.SkaModel.Opt.softStep_notry_cel
#print axioms Formalization.SkaModel.Opt.softStep_notry_cel
#print axioms Formalization.SkaModel.Opt.softStep_noreq_cel
