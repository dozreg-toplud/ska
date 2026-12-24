import lemmas.Total.GSwap
import lemmas.Total.GAvail
import lemmas.Total.PesMidProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Availability along an edge with one source, and across a swap (track TOT, run twenty-four, task 1)

Graph lemmas for the step of `+soft-emit` with tries (the free path), on the canonical availability `avOf`
(`GAvail.lean`: every path to the block has passed a block that defines the register).

* `avOf_succ`: where one block alone jumps to `t` (and `t` is not the entry), what is available at that block
  or defined by it is available at `t`.  The converse of the clause `edge` of `AvOK`.
* `gFrom_pred`: such a `t` reached from the entry, its one source is reached.
* `swap_av`: availability goes through the exchange of the ops at the end of one block (`GSwap.lean`) when the
  new ops define what the old ones did.
* `swap_read_av`: a register that an op of the old end reads and no op of it defines is, behind the exchange, a
  parameter of the block, defined by its body, or available at it.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- **Availability along an edge with one source.** -/
theorem avOf_succ {G : BG} {e s t r : Nat}
    (hpred : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = t → x = s) (hte : t ≠ e)
    (h : avOf G e s r ∨ ∃ b, G s = some b ∧ r ∈ blockDefs b) : avOf G e t r := by
  intro p hp
  generalize hq : t :: p = q at hp
  cases hp with
  | start =>
    cases hq
    exact absurd rfl hte
  | @step p0 o0 b j hp0 hb hj =>
    injection hq with e1 e2
    subst e2
    have hs : o0 = s := hpred o0 b j hb hj e1.symm
    subst hs
    rcases h with h | ⟨b', hb', hd⟩
    · obtain ⟨o', ho', hx⟩ := h p0 hp0
      exact ⟨o', List.mem_cons_of_mem _ ho', hx⟩
    · exact ⟨o0, List.mem_cons_self, b', hb', hd⟩

/-- **The one source of a reached block is reached.** -/
theorem gFrom_pred {G : BG} {e s t : Nat}
    (hpred : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = t → x = s) (hte : t ≠ e)
    (h : GFrom G e t) : GFrom G e s := by
  obtain ⟨p, hp⟩ := gFrom_path0 h
  generalize hq : t :: p = q at hp
  cases hp with
  | start =>
    cases hq
    exact absurd rfl hte
  | @step p0 o0 b j hp0 hb hj =>
    injection hq with e1 e2
    have hs : o0 = s := hpred o0 b j hb hj e1.symm
    subst hs
    exact gPath_from hp0 o0 p0 rfl

section swap

variable {G G' : BG} {e h : Nat} {par : List Nat} {body A B : List Pole} {fin : Termin}

/-- **Availability across the exchange.** -/
theorem swap_av (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) (hsub : ∀ r ∈ A.filterMap aliasDst, r ∈ B.filterMap aliasDst)
    {x r : Nat} (hav : avOf G e x r) : avOf G' e x r := by
  intro p hp
  obtain ⟨o', ho', b, hb, hd⟩ := hav p (swap_path hh hh' hoth hp)
  obtain ⟨b', hb', hall⟩ := swap_defs_old hh hh' hoth hsub hb
  exact ⟨o', ho', b', hb', hall r hd⟩

/-- **What the old end read from outside it is there behind the exchange.** -/
theorem swap_read_av (hG : GInv (fun _ => False) G e)
    (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) (hsub : ∀ r ∈ A.filterMap aliasDst, r ∈ B.filterMap aliasDst)
    (hx : GFrom G e h) {op : Pole} {r : Nat} (hop : op ∈ A) (hr : r ∈ aliasReads op)
    (hnA : r ∉ A.filterMap aliasDst) :
    r ∈ par ∨ r ∈ body.filterMap aliasDst ∨ avOf G' e h r := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
  have hrd : ReadAt (Blob.mk par (body ++ A) fin) (body.length + i) r := by
    refine readAt_body (op := op) ?_ hr
    show (body ++ A)[body.length + i]? = some op
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hi
  have hd : GDefd G r := by
    rcases hG.reads h _ _ r hx hh hrd with c | c
    · exact c
    · exact c.elim
  rcases (av_of_first hG.gFirst).read h _ _ r hx hh hrd hd with c | c | c
  · exact Or.inl c
  · right; left
    obtain ⟨op', hop', hd'⟩ := List.mem_filterMap.1 c
    have hm : op' ∈ body ++ A := List.mem_of_mem_take hop'
    rcases List.mem_append.1 hm with m | m
    · exact List.mem_filterMap.2 ⟨op', m, hd'⟩
    · exact absurd (List.mem_filterMap.2 ⟨op', m, hd'⟩) hnA
  · exact Or.inr (Or.inr (swap_av hh hh' hoth hsub c))

end swap

#print axioms avOf_succ
#print axioms gFrom_pred
#print axioms swap_read_av

end Formalization.SkaModel.Total
