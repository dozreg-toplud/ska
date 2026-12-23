import lemmas.Total.PesWalk
import lemmas.Opt.CelMemberFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+coerce-soft` keeps the local cell guard (track OPT, run two; (CEL))

`PesCel` (`lemmas/Opt/CelMemberFold.lean`), named there, is a theorem: `+coerce-soft` of a pessimized shape takes
the local form of the cell guard from the entry block `o` to the block `first` it returns.

The walk and `+soft-cons` write no block.  The block `fail` takes no register apart (`softCons_nosplit`) and has
no jump.  The chain of the tries is a fold of `+mono-try-call` from `o`: the state invariant `CSt`
(`lemmas/Opt/CelEmit.lean`) goes through it by `monoTryLoop_cel`, and the block it returns is guarded in its body.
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

/-- **(CEL) through `+coerce-soft`.** -/
theorem pesCel : QRetO.PesCel := by
  intro g4 g5 o first ned nd b rin np M SP hlab hL hrun
  unfold coerceSoftM at hrun
  obtain ⟨⟨nd', req⟩, g1, hW, hrun⟩ := bindO_some hrun
  obtain ⟨gx, s1, hget, hrun⟩ := bindO_some hrun
  have eg : some (g1, g1) = some (gx, s1) := hget
  cases eg
  obtain ⟨u1, c1, req1, e1, W⟩ := coerceSoftW_regs np ned [] g4 nd' req g1 hW (fun a ha => (M.given.2.1 a ha).2)
  have ereq : req1 = req := by rw [e1, List.append_nil]
  subst ereq
  have hb1 : g1.blocks = g4.blocks := u1.blocks
  by_cases c : req1 = [] ∨ g1.drop = true
  · have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', o) : CM TM (Need × Nat)) else _) g1 =
        some ((nd, first), g5) := hrun
    rw [if_pos c] at hrun'
    have e5 : some ((nd', o), g1) = some ((nd, first), g5) := hrun'
    cases e5
    rw [hb1, c1]; exact hL
  · have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', o) : CM TM (Need × Nat)) else _) g1 =
        some ((nd, first), g5) := hrun
    rw [if_neg c] at hrun'
    obtain ⟨⟨wal, kon, rub⟩, g2, hS, hrun'⟩ := bindO_some hrun'
    obtain ⟨fail, g3, hE, hrun'⟩ := bindO_some hrun'
    obtain ⟨first', g5', hfold, hrun'⟩ := bindO_some hrun'
    have e5 : some ((nd', first'), g5') = some ((nd, first), g5) := hrun'
    cases e5
    have hd1 : g1.drop = false := u1.drop.trans M.live
    have givlt : ∀ a ∈ flattenNeed nd, a < g1.re := fun a ha => by
      by_cases c' : a < g4.re
      · exact Nat.lt_of_lt_of_le c' u1.re
      · exact (W.high a (Nat.le_of_not_lt c')).2 (Or.inl ha)
    obtain ⟨u2, c2, -⟩ := softCons_reg nd 1 b.less g1 wal kon rub g2 hS givlt
    have hd2 : g2.drop = false := u2.drop.trans hd1
    have hb2 : g2.blocks = g4.blocks := u2.blocks.trans hb1
    have hbo2 : g2.bo = g4.bo := u2.bo.trans u1.bo
    have hre2 : g4.re ≤ g2.re := Nat.le_trans u1.re u2.re
    have hu : ∀ v, g4.re ≤ v → unproxy g4.cond v = v := fun v hv => by
      unfold unproxy
      cases e : HoonMap.get g4.cond v with
      | none => rfl
      | some w => have := (M.regs.2.2 v w e).1; omega
    obtain ⟨be, hbe⟩ := Option.isSome_iff_exists.mp SP.blk
    have C2 : CSt (unproxy g4.cond) o g2 :=
      ⟨by rw [hb2]; exact hL, fun k bl hk => by rw [hb2] at hk; rw [hbo2]; exact hlab k bl hk,
        fun k bl j hk hj => by
          rw [hb2] at hk ⊢
          exact Option.isSome_iff_exists.mp (SP.chase.tgt k bl hk j.there (by
            rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j, hj, rfl⟩)),
        hd2, by rw [hbo2]; exact hlab o be hbe⟩
    have Eo : Exposed (unproxy g4.cond) g2 o := by
      refine ⟨be, by rw [hb2]; exact hbe, fun i p s hp hs => ?_⟩
      rcases hL o (renBlob (unproxy g4.cond) be) i p s (renView_get hbe) hp hs with h1 | ⟨-, he, -⟩
      · exact h1
      · exact absurd rfl he
    obtain ⟨C3, M3, E3, -, -⟩ := emit_cel (c := ⟨[], kon, jumpOpR b rin (some rub) []⟩) C2 hE
      (guardIn_nosplit (fun p hp => by
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        exact softCons_nosplit [] nd 1 b.less g1 g2 wal kon rub hS p0 hp0 _))
      (fun j hj => by
        have hj' : j ∈ getJmps (jumpOpR b rin (some rub) []) := hj
        rw [jumpOpR_jmpsA] at hj'; cases hj')
    have c3 : g3.cond = g2.cond := ((RunSpec.KeepsCD.emit _) g2 fail g3 hE).1
    obtain ⟨C5, M5, E5⟩ := pesFold_cel hu fail
      (fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r fail)
      (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req1 o g3 g5 first hfold C3 (Nat.le_trans hre2 M3.re)
      (fun rm hrm => by
        have h1 : rm.1 < g1.re := givlt rm.1 (W.src rm hrm).1
        have h3 : g1.re ≤ g3.re := Nat.le_trans u2.re M3.re
        by_cases c' : rm.1 < g4.re
        · have := Total.unproxy_lt M.regs.2.2 c'
          have := u1.re
          omega
        · rw [hu _ (Nat.le_of_not_lt c')]; omega)
      E3 (M3.exp Eo)
    have c5 : g5.cond = g3.cond :=
      ((RunSpec.KeepsCD.foldlM _ (fun nxt (x : Nat × Need) => by
        obtain ⟨r, n⟩ := x; exact RunSpec.KeepsCD.monoTryCall n nxt r fail) req1 o) g3 first g5 hfold).1
    rw [c5, c3, c2, c1]
    refine celLocal_reent C5.loc (fun cc hcc => ?_)
    obtain ⟨bf, hbf, hG⟩ := E5
    rw [renView_get hbf] at hcc
    cases hcc
    exact hG

/-- **(CEL-N) from the walk side alone**: `celMember_of` with `pesCel`. -/
theorem celMember_of_lazy (hW : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSP : SoftPre)
    (hCL : QRetO.CelLazy) : QRetO.CelMember :=
  QRetO.celMember_of hW hC hS hP hSP hCL pesCel

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.pesCel
#check @Formalization.SkaModel.Opt.celMember_of_lazy
#print axioms Formalization.SkaModel.Opt.pesCel
#print axioms Formalization.SkaModel.Opt.celMember_of_lazy
