import proofs.Total.PesWalk
import proofs.Sound.Optimizer.CelMemberFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+coerce-soft` keeps the local cell guard ((CEL))

`PesCel` (`proofs/Sound/Optimizer/CelMemberFold.lean`), named there, is a theorem: `+coerce-soft` of a pessimized shape takes
the local form of the cell guard from the entry block `o` to the block `first` it returns.

The walk and `+soft-cons` write no block.  The conses of the walk are a block of their own in front of `o`: they
take no register apart (`coerceSoftW_nosplit`).  The block of `+soft-back` is guarded in its body
(`softBack_guard`: the conses take no register apart, `+conv` behind the call by subject has a `%cel` in front of
each `%hed` and `%tal`) and has no jump.  The chain of the tries is a fold of `+mono-try-call` from that block: the state invariant `CSt`
(`proofs/Sound/Optimizer/CelEmit.lean`) goes through it by `monoTryLoop_cel`, and the block it returns is guarded in its body.
The entry moves from `o` to `first`: `celLocal_reent` (a block guarded in its body may be the entry).

* `celLocal_reent`, `pesFold_cel`.
* **`pesCel : PesCel`**.
* **`celMember_of_lazy : WalkPreN → CoerceMid → SoftMid → PesMid → SoftPre → CelLazy → CelMember`**.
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

/-- **A block guarded in its body may be the entry.** -/
theorem celLocal_reent {V : Nat → Option Blob} {o first : Nat} (h : CelLocal V o)
    (hf : ∀ c, V first = Option.some c → GuardIn c.body) : CelLocal V first := by
  intro k c i p s hc hp hs
  rcases h k c i p s hc hp hs with h1 | ⟨h0, -, rest⟩
  · exact Or.inl h1
  · by_cases hk : k = first
    · subst hk; exact Or.inl (hf c hc i p s hp hs)
    · exact Or.inr ⟨h0, hk, rest⟩

/-- **The chain of the tries of `+coerce-soft` keeps the state invariant**, and the block it returns is guarded
in its body. -/
theorem pesFold_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) (fail : Nat)
    (f : Nat → (Nat × Need) → CM TM Nat) (hf : ∀ nxt x, f nxt x = monoTryCall x.2 nxt x.1 fail) :
    ∀ (req : List (Nat × Need)) (nxt : Nat) (g g' : Comp.Gen TM) (a : Nat),
    (req.foldlM f nxt : CM TM Nat) g = some (a, g') → CSt u ent g → R ≤ g.re →
    (∀ t ∈ req, u t.1 < g.re) → Exposed u g fail → Exposed u g nxt →
    CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a := by
  intro req
  induction req with
  | nil =>
    intro nxt g g' a h C hR ht hfl hn
    have h' : some (nxt, g) = some (a, g') := h
    cases h'; exact ⟨C, Mono.refl _, hn⟩
  | cons x req ih =>
    intro nxt g g' a h C hR ht hfl hn
    rw [List.foldlM_cons] at h
    obtain ⟨n, g1, e1, h⟩ := bindC_some h
    rw [hf] at e1
    obtain ⟨C1, M1, E1⟩ := monoTryLoop_cel hu _ _ _ _ _ _ _ e1 C hR (ht x List.mem_cons_self) hfl hn
    obtain ⟨C2, M2, E2⟩ := ih _ _ _ _ h C1 (Nat.le_trans hR M1.re)
      (fun t' ht' => Nat.lt_of_lt_of_le (ht t' (List.mem_cons_of_mem _ ht')) M1.re) (M1.exp hfl) E1
    exact ⟨C2, M1.trans M2, E2⟩

/-! ## The conses of the walk and the block of `+soft-back` -/

/-- The conses of `+whole-need` take no register apart. -/
theorem wholeNeed_rnosplit : ∀ (ned : Need) (g g' : Comp.Gen TM) (bot : Need) (ops : List Pole),
    wholeNeed ned g = some ((bot, ops), g') → ∀ x ∈ ops, ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none
  | Need.none, g, g', bot, ops, h => by unfold wholeNeed at h; cases h
  | Need.lax _ _ _ _, g, g', bot, ops, h => by unfold wholeNeed at h; cases h
  | Need.this r, g, g', bot, ops, h => by
    unfold wholeNeed at h
    have e : some ((Need.this r, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    exact fun x hx => absurd hx List.not_mem_nil
  | Need.both r a b, g, g', bot, ops, h => by
    unfold wholeNeed at h
    have e : some ((Need.both r a b, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    exact fun x hx => absurd hx List.not_mem_nil
  | Need.pair p q, g, g', bot, ops, h => by
    unfold wholeNeed at h
    obtain ⟨⟨hh, a⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨tt, b⟩, g2, h2, h⟩ := bindC_some h
    have n1 := wholeNeed_rnosplit p g g1 hh a h1
    have n2 := wholeNeed_rnosplit q g1 g2 tt b h2
    have h' : (match needTop hh, needTop tt with
      | some rh, some rt => pure (Need.both g2.re hh tt, a ++ b ++ [Pole.con rh rt g2.re])
      | _, _ => crashM : CM TM (Need × List Pole)) ({ g2 with re := g2.re + 1 } : Comp.Gen TM) =
        some ((bot, ops), g') := h
    cases eh : needTop hh with
    | none => rw [eh] at h'; cases h'
    | some rh =>
      cases et : needTop tt with
      | none => rw [eh, et] at h'; cases h'
      | some rt =>
        rw [eh, et] at h'
        have e : some ((Need.both g2.re hh tt, a ++ b ++ [Pole.con rh rt g2.re]),
            ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) = some ((bot, ops), g') := h'
        cases e
        intro x hx u
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact n1 x hx u
          · exact n2 x hx u
        · rw [List.mem_singleton.1 hx]; rfl

/-- The walk of one half adds no op that takes a register apart, at any requests and conses. -/
def NHalf (p : NeedOrd) (h : Need) : Prop :=
  ∀ (req : List (Nat × Need)) (kon : List Pole) (g : Comp.Gen TM) (nd : Need) (req' : List (Nat × Need))
    (kon' : List Pole) (g' : Comp.Gen TM),
    (coerceSoftW p h req kon : CM TM (Need × List (Nat × Need) × List Pole)) g = some ((nd, req', kon'), g') →
    (∀ x ∈ kon, ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none) →
    ∀ x ∈ kon', ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none

/-- The walk of the two halves (the local `go` of `coerceSoftW`), `F` what is made of them. -/
theorem goN {p q : NeedOrd} {h t : Need} {req : List (Nat × Need)} {kon : List Pole} {g g' : Comp.Gen TM}
    {α : Type} {F : Need → Need → List (Nat × Need) → List Pole → CM TM α} {out : α}
    (hrun : (do
      let (hed, req1, kon1) ← coerceSoftW p h req kon
      let (tel, req2, kon2) ← coerceSoftW q t req1 kon1
      F hed tel req2 kon2 : CM TM α) g = some (out, g'))
    (ihp : NHalf p h) (ihq : NHalf q t)
    (hk : ∀ x ∈ kon, ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none) :
    ∃ g2 hed tel r2 k2, (∀ x ∈ k2, ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none) ∧
      F hed tel r2 k2 g2 = some (out, g') := by
  obtain ⟨⟨hed, r1, k1⟩, g1, e1, hrun⟩ := bindO_some hrun
  obtain ⟨⟨tel, r2, k2⟩, g2, e2, hrun⟩ := bindO_some hrun
  exact ⟨g2, hed, tel, r2, k2, ihq _ _ _ _ _ _ _ e2 (ihp _ _ _ _ _ _ _ e1 hk), hrun⟩

/-- **The conses of the walk of `+coerce-soft` take no register apart**: they are the conses of `+whole-need` and
the moves of the consed nouns. -/
theorem coerceSoftW_nosplit : ∀ (np : NeedOrd) (ned : Need), NHalf np ned := by
  intro np
  induction np with
  | none =>
    intro ned req kon g nd req' kon' g' hrun hk
    by_cases c : ned = Need.none
    · subst c
      have e1 : some ((Need.none, req, kon), g) = some ((nd, req', kon'), g') := hrun
      cases e1
      exact hk
    · simp [coerceSoftW, c, crashM] at hrun
  | lax p q _ _ =>
    intro ned req kon g nd req' kon' g' hrun
    cases hrun
  | this =>
    intro ned req kon g nd req' kon' g' hrun hk
    have one : ∀ n : Need, n = ned →
        some ((Need.this g.re, (g.re, n) :: req, kon), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
          some ((nd, req', kon'), g') → ∀ x ∈ kon', ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none := by
      intro n en e1
      cases e1
      exact hk
    cases ned with
    | this r =>
      have e1 : some ((Need.this r, req, kon), g) = some ((nd, req', kon'), g') := hrun
      cases e1
      exact hk
    | none =>
      have e1 : some ((Need.this g.re, req, kon), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
        some ((nd, req', kon'), g') := hrun
      cases e1
      exact hk
    | pair h t => exact one _ rfl hrun
    | both r h t => exact one _ rfl hrun
    | lax gg r h t => exact one _ rfl hrun
  | pair p q ihp ihq =>
    intro ned req kon g nd req' kon' g' hrun hk
    have cons : ∀ {r : Nat} {hed tel : Need} {r2 : List (Nat × Need)} {k2 : List Pole} {g2 : Comp.Gen TM},
        (∀ x ∈ k2, ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none) →
        tailCons r hed tel r2 k2 g2 = some ((nd, req', kon'), g') →
        ∀ x ∈ kon', ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none := by
      intro r hed tel r2 k2 g2 hk2 h
      obtain ⟨w, bh, bt, ops, hw, -, -, rfl⟩ := tailCons_inv h
      intro x hx u
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact hk2 x hx u
        · exact wholeNeed_rnosplit _ _ _ _ _ hw x hx u
      · rw [List.mem_singleton.1 hx]; rfl
    cases ned with
    | none =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailPlain Need.pair) hrun (ihp _) (ihq _) hk
      obtain ⟨-, -, rfl, -⟩ := tailPlain_inv h
      exact hk2
    | pair h t =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailPlain Need.pair) hrun (ihp _) (ihq _) hk
      obtain ⟨-, -, rfl, -⟩ := tailPlain_inv h
      exact hk2
    | this r =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailCons r) hrun (ihp _) (ihq _) hk
      exact cons hk2 h
    | both r h t =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailCons r) hrun (ihp _) (ihq _) hk
      exact cons hk2 h
    | lax gg r h t => cases hrun
  | both p q ihp ihq =>
    intro ned req kon g nd req' kon' g' hrun hk
    cases ned with
    | none =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailPlain (Need.both g.re))
        (g := { g with re := g.re + 1 }) hrun (ihp _) (ihq _) hk
      obtain ⟨-, -, rfl, -⟩ := tailPlain_inv h
      exact hk2
    | this r =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailPlain (Need.both r)) hrun (ihp _) (ihq _) hk
      obtain ⟨-, -, rfl, -⟩ := tailPlain_inv h
      exact hk2
    | pair h t =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailPlain (Need.both g.re))
        (g := { g with re := g.re + 1 }) hrun (ihp _) (ihq _) hk
      obtain ⟨-, -, rfl, -⟩ := tailPlain_inv h
      exact hk2
    | both r h t =>
      obtain ⟨g2, hed, tel, r2, k2, hk2, h⟩ := goN (F := tailPlain (Need.both r)) hrun (ihp _) (ihq _) hk
      obtain ⟨-, -, rfl, -⟩ := tailPlain_inv h
      exact hk2
    | lax gg r h t => cases hrun

/-- **The block of `+soft-back` is one `+emit` of a block guarded in its body, with no jump.**  At the shape `~`
the block is the conses and the jump by subject.  At a cell the call by subject stands behind the conses and
`+conv` behind the call: each `%hed` and `%tal` of `+conv` stands behind the `%cel` of its register
(`conv_splits`). -/
theorem softBack_guard {u : Nat → Nat} {R : Nat} (hu : ∀ v, R ≤ v → u v = v) {mine : Rets} {kon : List Pole}
    {b : Bell} {rin : Option Ring} {rub : Nat} {g gp : Comp.Gen TM} {pes : Nat}
    (h : softBack mine kon b rin rub g = some (pes, gp))
    (hk : ∀ x ∈ kon, Glue.splitReg (renPole u x) = none) (hR : R ≤ g.re) :
    ∃ (bP : Blob) (R' : Nat), g.re ≤ R' ∧ (emit bP : CM TM Nat) { g with re := R' } = some (pes, gp) ∧
      GuardIn (bP.body.map (renPole u)) ∧ getJmps bP.fin = [] := by
  unfold softBack at h
  cases mine with
  | one =>
    refine ⟨_, g.re, Nat.le_refl _, h, guardIn_nosplit (fun x hx => ?_), by cases rin <;> rfl⟩
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    exact hk x0 hx0
  | pair p q =>
    obtain ⟨w, ga, h1, k1⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (w, ga) := h1
    cases e1
    obtain ⟨v, gb, h2, k2⟩ := bindC_some k1
    obtain ⟨e2, ev⟩ := regsN_spec _ _ _ _ h2
    obtain ⟨y0, gc, h3, k3⟩ := bindC_some k2
    have e3 : gb = gc := by
      cases v with
      | nil => cases h3
      | cons x xs => cases h3; rfl
    rw [e3] at e2 h2
    obtain ⟨ops, gd, h4, h5⟩ := bindC_some k3
    obtain ⟨c1, c2, -⟩ := conv_regs _ _ _ _ _ _ h4
    have hbre : gc.re = g.re + 1 + (Rets.pair p q).size := by rw [e2]
    have e7 : gd = { g with re := gd.re } := c1.trans (by rw [e2])
    rw [e7] at h5
    have hS : ∀ C : Nat → Prop, SplitsIn C (ops.map (renPole u)) :=
      conv_splits hu (Rets.pair p q) g.re v gc gd ops h4 hR (by rw [hbre]; omega)
    have out : ∀ o1 : Pole, Glue.splitReg (renPole u o1) = none →
        GuardIn ((kon ++ [o1] ++ ops).map (renPole u)) := by
      intro o1 ho
      rw [List.map_append, List.map_append]
      exact guardIn_of_splitsIn (splitsIn_append.2 ⟨splitsIn_append.2
        ⟨splitsIn_nosplit (fun x hx => by obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx; exact hk x0 hx0),
          splitsIn_nosplit (fun x hx => by
            rw [List.map_singleton, List.mem_singleton] at hx; rw [hx]; exact ho)⟩, hS _⟩)
    refine ⟨_, gd.re, by omega, h5, ?_, rfl⟩
    cases rin with
    | none => exact out _ rfl
    | some r => exact out _ rfl

/-- **(CEL) through `+coerce-soft`.**  The block of the conses of the walk takes no register apart and hops to the
entry block; the block of `+soft-back` is guarded in its body; the tries go by `pesFold_cel`. -/
theorem pesCel : QRetO.PesCel := by
  intro mine g4 g5 o first ned nd b rin np M SP hlab hL hrun
  unfold coerceSoftM at hrun
  obtain ⟨⟨nd', req, kon⟩, g1, hW, hrun⟩ := bindO_some hrun
  obtain ⟨gx, s1, hget, hrun⟩ := bindO_some hrun
  have eg : some (g1, g1) = some (gx, s1) := hget
  cases eg
  have hkn : ∀ x ∈ kon, ∀ u : Nat → Nat, Glue.splitReg (renPole u x) = none :=
    coerceSoftW_nosplit np ned [] [] g4 nd' req kon g1 hW (fun x hx => absurd hx List.not_mem_nil)
  obtain ⟨u1, c1, req1, k1, e1, ek, hK, W⟩ := coerceSoftW_regs np ned [] [] g4 nd' req kon g1 hW
    (fun a ha => (M.given.2.1 a ha).2)
  have ereq : req1 = req := by rw [e1, List.append_nil]
  subst ereq
  have hb1 : g1.blocks = g4.blocks := u1.blocks
  have hbo1 : g1.bo = g4.bo := u1.bo
  have hd1 : g1.drop = false := u1.drop.trans M.live
  have hu : ∀ v, g4.re ≤ v → unproxy g4.cond v = v := fun v hv => by
    unfold unproxy
    cases e : HoonMap.get g4.cond v with
    | none => rfl
    | some w => have := (M.regs.2.2 v w e).1; omega
  obtain ⟨be, hbe⟩ := Option.isSome_iff_exists.mp SP.blk
  have C1 : CSt (unproxy g4.cond) o g1 :=
    ⟨by rw [hb1]; exact hL, fun k bl hk => by rw [hb1] at hk; rw [hbo1]; exact hlab k bl hk,
      fun k bl j hk hj => by
        rw [hb1] at hk ⊢
        exact Option.isSome_iff_exists.mp (SP.chase.tgt k bl hk j.there (by
          rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j, hj, rfl⟩)),
      hd1, by rw [hbo1]; exact hlab o be hbe⟩
  have Eo : Exposed (unproxy g4.cond) g1 o := by
    refine ⟨be, by rw [hb1]; exact hbe, fun i p s hp hs => ?_⟩
    rcases hL o (renBlob (unproxy g4.cond) be) i p s (renView_get hbe) hp hs with h1 | ⟨-, he, -⟩
    · exact h1
    · exact absurd rfl he
  -- the block of the conses of the walk, if there is one
  obtain ⟨body, gb, hb, hrun⟩ := bindO_some hrun
  have hbody : CSt (unproxy g4.cond) o gb ∧ Mono g1 gb ∧ Exposed (unproxy g4.cond) gb body ∧
      gb.cond = g1.cond := by
    by_cases ck : kon = []
    · rw [ite_eq_left (Or.inl ck)] at hb
      have e2 : some (o, g1) = some (body, gb) := hb
      cases e2
      exact ⟨C1, Mono.refl _, Eo, rfl⟩
    · rw [ite_eq_right (by rw [hd1]; simpa using ck)] at hb
      obtain ⟨Cb, Mb, Eb, -, -⟩ := emit_cel (c := ⟨[], kon, Termin.hop (jmp0 o)⟩) C1 hb
        (guardIn_nosplit (fun p hp => by
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          exact hkn p0 hp0 _))
        (fun j hj => by
          have hj' : j ∈ [jmp0 o] := hj
          rw [List.mem_singleton.1 hj']
          exact Eo)
      exact ⟨Cb, Mb, Eb, ((RunSpec.KeepsCD.emit _) g1 body gb hb).1⟩
  obtain ⟨Cb, Mb, Eb, cb⟩ := hbody
  by_cases c : req1 = []
  · have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', body) : CM TM (Need × Nat)) else _) gb =
        some ((nd, first), g5) := hrun
    rw [ite_eq_left (Or.inl c)] at hrun'
    have e5 : some ((nd', body), gb) = some ((nd, first), g5) := hrun'
    cases e5
    rw [cb, c1]
    refine celLocal_reent Cb.loc (fun cc hcc => ?_)
    obtain ⟨bf, hbf, hG⟩ := Eb
    rw [renView_get hbf] at hcc
    cases hcc
    exact hG
  · have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', body) : CM TM (Need × Nat)) else _) gb =
        some ((nd, first), g5) := hrun
    rw [ite_eq_right (by rw [hd1]; simpa using c)] at hrun'
    obtain ⟨⟨wal, kon2, rub⟩, g2, hS, hrun'⟩ := bindO_some hrun'
    obtain ⟨fail, g3, hE, hrun'⟩ := bindO_some hrun'
    obtain ⟨first', g5', hfold, hrun'⟩ := bindO_some hrun'
    have e5 : some ((nd', first'), g5') = some ((nd, first), g5) := hrun'
    cases e5
    have givlt : ∀ a ∈ flattenNeed nd, a < g1.re := fun a ha => by
      by_cases c' : a < g4.re
      · exact Nat.lt_of_lt_of_le c' u1.re
      · exact (W.high a (Nat.le_of_not_lt c')).2 (Or.inl ha)
    obtain ⟨u2, c2, -⟩ := softCons_reg nd 1 b.less gb wal kon2 rub g2 hS
      (fun a ha => Nat.lt_of_lt_of_le (givlt a ha) Mb.re)
    have hd2 : g2.drop = false := u2.drop.trans Cb.drop
    have C2 : CSt (unproxy g4.cond) o g2 :=
      ⟨by rw [u2.blocks]; exact Cb.loc, fun k bl hk => by rw [u2.blocks] at hk; rw [u2.bo]; exact Cb.lab k bl hk,
        fun k bl j hk hj => by rw [u2.blocks] at hk ⊢; exact Cb.tgt k bl j hk hj, hd2,
        by rw [u2.bo]; exact Cb.ent⟩
    have M2 : Mono gb g2 := ⟨u2.re, fun k bl hk => by rw [u2.blocks]; exact hk⟩
    have hre2 : g4.re ≤ g2.re := Nat.le_trans u1.re (Nat.le_trans Mb.re u2.re)
    obtain ⟨bP, R', hR', hE', hG, hJ⟩ := softBack_guard hu hE
      (fun p hp => softCons_nosplit [] nd 1 b.less gb g2 wal kon2 rub hS p hp _) hre2
    obtain ⟨C3, M3, E3, -, -⟩ := emit_cel (c := bP) (C2.reTo R') hE' hG
      (fun j hj => by rw [hJ] at hj; cases hj)
    have c3 : g3.cond = g2.cond := ((RunSpec.KeepsCD.emit _) _ fail g3 hE').1
    obtain ⟨C5, M5, E5⟩ := pesFold_cel hu fail
      (fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r fail)
      (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req1 body g3 g5 first hfold C3
      (Nat.le_trans hre2 (Nat.le_trans hR' M3.re))
      (fun rm hrm => by
        have h1 : rm.1 < g1.re := givlt rm.1 (W.src rm hrm).1
        have h3 : g1.re ≤ g3.re := Nat.le_trans Mb.re (Nat.le_trans u2.re (Nat.le_trans hR' M3.re))
        by_cases c' : rm.1 < g4.re
        · have := Total.unproxy_lt M.regs.2.2 c'
          have := u1.re
          omega
        · rw [hu _ (Nat.le_of_not_lt c')]; omega)
      E3 (M3.exp ((Mono.reTo hR').exp (M2.exp Eb)))
    have c5 : g5.cond = g3.cond :=
      ((RunSpec.KeepsCD.foldlM _ (fun nxt (x : Nat × Need) => by
        obtain ⟨r, n⟩ := x; exact RunSpec.KeepsCD.monoTryCall n nxt r fail) req1 body) g3 first g5 hfold).1
    rw [c5, c3, c2, cb, c1]
    refine celLocal_reent C5.loc (fun cc hcc => ?_)
    obtain ⟨bf, hbf, hG'⟩ := E5
    rw [renView_get hbf] at hcc
    cases hcc
    exact hG'

/-- **(CEL-N) from the walk side alone**: `celMember_of` with `pesCel`. -/
theorem celMember_of_lazy (hW : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSP : SoftPre)
    (hCL : QRetO.CelLazy) : QRetO.CelMember :=
  QRetO.celMember_of hW hC hS hP hSP hCL pesCel

end Opt
end SkaModel
end Formalization
