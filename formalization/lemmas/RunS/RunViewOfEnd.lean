import lemmas.RunS.RunViewOf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SEP) at the end with no step form, where the entry reaches; (REQ-PAR) from `StOK` (track V, run two, 2026-12-23)

Run one derived the fields `view` and `psrc` at the end state from four clauses, of which (SEP) ("no register live
at a block is a parameter of a block at or below it") had no step form.  This file takes (SEP) out of the end
derivation wherever block 0 reaches:

* `Scope.sepReach`: in a graph with a scope that owes nothing to the entry, (ONCE-ALL) and the falling rank, a
  register owed to a block THAT THE ENTRY REACHES is no parameter of a block at or below it.  (On a path from the
  entry the register is defined by a block strictly above; by (ONCE-ALL) that block is the block of the parameter,
  which is at or below: the rank says no.)  No walk in it, no step form.
* `Scope.downReach`, `gInv_of_scope_dead`: so the clause `down` holds at every block that the entry reaches, and
  `GInv` needs `down` from outside only at the blocks that the entry does NOT reach (`DownAt G (¬ reached)`).
* `preViewN_gInvR`, `preView_gInvR`, `preViewN_psrcR`: the end derivations with (SEP) gone: (LIVE-END), (ONCE-ALL),
  the posts `Post.th_args`, `TermOK`, `Post.th_blk`, and the two clauses of the DEAD blocks: `down` at the blocks
  that block 0 does not reach, and `psrc` at the head blocks that block 0 does not reach.

WHY THE DEAD BLOCKS STAY (a refutation by a hand-built graph of "(LIVE-END) + (ONCE-ALL) + rank give (SEP) at every
block"): blocks `0: [~ ~ hop 1]`, `1: [~ ~ don]`, and dead `2: [~ [inc r9 r8] hop [r7] 3]`, `3: [[r9] ~ hop 1]`.
(LIVE-END) holds (nothing is live at block 1), every register has one defining place, the rank falls; `r9` is
live at block 2 and a parameter of block 3 below it.  `down` itself holds there (block 2 passes `r7`), so (SEP)
at every block is more than the fields ask; with `2: [~ ~ hop [r9] 3]` the same three clauses hold and `down` is
false.  The fields speak of every block (`DownPar` of track TOT), so the dead blocks need a clause of the walk.

* `reqPar_of_ok`: **(REQ-PAR) is no clause of its own**: a request op stands at the head block of an open call
  (`reqOps_head`), and the head block of an open call has no parameter (`CallShape.head` of `StOK.dom.shape`).
  `head_ne_zero_of_ok`: the head of an open call is not the label 0 (`CallShape.pos`).

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- On a path from the entry, every block before the last is above the last in the rank. -/
theorem gPath_rank {G : BG} {ρ : Nat → Nat} (hρ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {e : Nat} : ∀ {l : List Nat}, GPath G e l → ∀ o p, l = o :: p → ∀ x ∈ p, ρ o < ρ x := by
  intro l h
  induction h with
  | start =>
    intro o p e1 x hx
    cases e1
    cases hx
  | @step p1 o1 b j hp hb hj ih =>
    intro o p e1 x hx
    cases e1
    have h1 := hρ o1 b j hb hj
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact Nat.lt_trans h1 (ih o1 p1 rfl x hx)

/-- **(SEP) at a block that the entry reaches, with no step form**: a register owed to it is no parameter of a
block at or below it. -/
theorem Scope.sepReach {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {e : Nat} (he : ∀ r, ¬ Av e r)
    (hU : OnceAll G) {ρ : Nat → Nat} (hρ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {o r : Nat} (ho : GFrom G e o) (hl : Av o r) {z : Nat} {bz : Blob} (hz : GFrom G o z) (hbz : G z = some bz) :
    r ∉ bz.par := by
  intro hrz
  obtain ⟨p, hp⟩ := gPath_of_gFrom (e := e) ho [] GPath.start
  obtain ⟨o', ho', b', hb', hd⟩ := hS.above he hp o p rfl r hl
  have hd' : r ∈ b'.par ++ b'.body.filterMap aliasDst := hd
  have hoz : o' = z := by
    rcases List.mem_append.1 hd' with h | h
    · exact (Prod.mk.inj (hU r (o', none) (z, none) ⟨b', hb', h⟩ ⟨bz, hbz, hrz⟩)).1
    · obtain ⟨op, hop, hdst⟩ := List.mem_filterMap.1 h
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hop
      exact (Prod.mk.inj (hU r (o', some n) (z, none) ⟨b', op, hb', hn, hdst⟩ ⟨bz, hbz, hrz⟩)).1
  subst hoz
  have h1 := gPath_rank hρ hp o p rfl o' ho'
  have h2 := rank_from hρ hz
  omega

/-- A register read at a place of a block that the entry reaches, and no parameter of that block, is no parameter
of a block at or below it (`noPar_below` without (PAR-BELOW) and (SEP)). -/
theorem Scope.noParReach {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {e : Nat} (he : ∀ r, ¬ Av e r)
    (hU : OnceAll G) {ρ : Nat → Nat} (hρ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {k : Nat} {b : Blob} {i r : Nat} (hk : GFrom G e k) (hb : G k = some b) (hr : ReadAt b i r) (hp : r ∉ b.par)
    {z : Nat} {bz : Blob} (hz : GFrom G k z) (hbz : G z = some bz) : r ∉ bz.par := by
  rcases hS.read k b i r hb hr with h | h | h
  · exact hS.sepReach he hU hρ hk h hz hbz
  · exact absurd h hp
  · intro hrz
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_mem_take hop)
    have e' := hU r (k, some n) (z, none) ⟨b, op, hb, hn, hd⟩ ⟨bz, hbz, hrz⟩
    exact absurd (Prod.mk.inj e').2 (by simp)

/-- The clause `down` of `GInv` at the blocks of a class. -/
def DownAt (G : BG) (P : Nat → Prop) : Prop := ∀ y b j, P y → G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args →
  ∀ z bz, GFrom G j.there z → G z = some bz → r ∉ bz.par

/-- **The clause `down` at every block that the entry reaches**, from (SCOPE), (ONCE-ALL) and the falling rank. -/
theorem Scope.downReach {G : BG} {Av : Nat → Nat → Prop} (hS : Scope G Av) {e : Nat} (he : ∀ r, ¬ Av e r)
    (hU : OnceAll G) {ρ : Nat → Nat} (hρ : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    DownAt G (GFrom G e) := by
  intro y b j hy hb hj r hr z bz hz hbz
  by_cases hp : r ∈ b.par
  · intro hrz
    have e' : y = z := (Prod.mk.inj (hU r (y, none) (z, none) ⟨b, hb, hp⟩ ⟨bz, hbz, hrz⟩)).1
    have h1 := hρ y b j hb hj
    have h2 : ρ z ≤ ρ j.there := rank_from hρ hz
    subst e'
    omega
  · exact hS.noParReach he hU hρ hy hb (Or.inr ⟨rfl, jmp_arg_fin hj hr⟩) hp (GFrom.step hb hj hz) hbz

/-- **The four path clauses with `down` owed only at the dead blocks**: (SCOPE) that owes nothing to the entry,
(ONCE-ALL), the falling rank, and `down` at the blocks that the entry does not reach. -/
theorem gInv_of_scope_dead {G : BG} {Av : Nat → Nat → Prop} {e : Nat} (In : Nat → Prop) (hS : Scope G Av)
    (he : ∀ r, ¬ Av e r) (hU : OnceAll G)
    (hR : ∃ ρ : Nat → Nat, ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    (hD : DownAt G (fun y => ¬ GFrom G e y)) : GInv In G e := by
  obtain ⟨ρ, hρ⟩ := hR
  refine gInv_of_scope In hS he hU (fun y b j hb hj r hr z bz hz hbz => ?_)
  by_cases hy : GFrom G e y
  · exact hS.downReach he hU hρ y b j hy hb hj r hr z bz hz hbz
  · exact hD y b j hy hb hj r hr z bz hz hbz

/-- **THE END DERIVATION, mono `|`, with no (SEP)** (the field `view` of `PreOptNRest`): (LIVE-END), (ONCE-ALL) of
the view with soft labels, the posts `Post.th_args`, `TermOK`, `Post.th_blk`, and the clause `down` at the blocks
that block 0 does not reach. -/
theorem preViewN_gInvR {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hU : OnceAll (preViewN nex s))
    (hth : nex.th.args = []) (hT : TermOK s.g) (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hD : DownAt (preViewN nex s) (fun y => ¬ GFrom (preViewN nex s) 0 y)) :
    GInv (fun _ => False) (preViewN nex s) 0 := by
  have hS : Scope (noZero (preViewN nex s)) (Live (viewE nex.laz.ents s)) := by
    rw [noZero_preViewN]; exact Live.scope _
  exact gInv_of_scope_dead _ (hS.addEntry (preViewN_zero nex s) hL hth) (fun r h => h.1 rfl) hU
    (view_term (preViewN_zero nex s) (preViewN_viewOf nex s) hT hb).2 hD

/-- **THE END DERIVATION, mono `&`, with no (SEP)** (the field `view` of `PreOptRest`): the same, on a state with
no soft label and no open soft call (`runModel_true_sofp`). -/
theorem preView_gInvR {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hU : OnceAll (preViewN nex s))
    (hth : nex.th.args = []) (hT : TermOK s.g) (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hs : ∀ o, HoonMap.get s.sofp o = none) (hq : s.soft = HoonMap.empty)
    (hD : DownAt (preViewN nex s) (fun y => ¬ GFrom (preViewN nex s) 0 y)) :
    GInv (fun _ => False) (preView nex s) 0 := by
  rw [← preViewN_noSoft hs hq]
  exact preViewN_gInvR hL hU hth hT hb hD

/-- **THE END DERIVATION OF `psrc`, with no (SEP)** (the field `psrc` of `PreOptNRest`): (LIVE-END), (ONCE-ALL),
(REQ-PAR), the posts, and the clause itself at the head blocks that block 0 does not reach. -/
theorem preViewN_psrcR {nex : NextL LS} {s : GenSf TM} (hL : LiveEnd nex s) (hU : OnceAll (preViewN nex s))
    (hth : nex.th.args = []) (hT : TermOK s.g) (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hk0 : ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ 0)
    (hQ : ∀ k b0, HoonMap.get s.g.blocks k = some b0 → ∀ op ∈ reqOps s.soft k,
      ∀ r ∈ aliasReads (renPole (unproxy s.g.cond) op), r ∉ b0.par.map (unproxy s.g.cond))
    (hPd : ∀ k op r z bz, ¬ GFrom (preViewN nex s) 0 k → op ∈ reqOps s.soft k →
      r ∈ aliasReads (renPole (unproxy s.g.cond) op) → GFrom (preViewN nex s) k z → preViewN nex s z = some bz →
      r ∉ bz.par) :
    ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
      GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par := by
  have hS : Scope (noZero (preViewN nex s)) (Live (viewE nex.laz.ents s)) := by
    rw [noZero_preViewN]; exact Live.scope _
  have hS' := hS.addEntry (preViewN_zero nex s) hL hth
  obtain ⟨ρ, hρ⟩ := (view_term (preViewN_zero nex s) (preViewN_viewOf nex s) hT hb).2
  intro k op r z bz hop hr hz hbz
  by_cases hreach : GFrom (preViewN nex s) 0 k
  · have hk : k ≠ 0 := by
      obtain ⟨o, c, hc, e⟩ := reqOps_head hop
      exact e ▸ hk0 o c hc
    cases hg : preViewN nex s k with
    | none =>
      cases hz with
      | refl => rw [hg] at hbz; cases hbz
      | step hb' _ _ => rw [hg] at hb'; cases hb'
    | some bk =>
      have hg' := hg
      unfold preViewN at hg'
      rw [if_neg hk] at hg'
      obtain ⟨b0, hb0, e⟩ := Option.map_eq_some_iff.1 hg'
      subst e
      have hmem : renPole (unproxy s.g.cond) op ∈ fillOps (entOwn nex s k) ++
          (b0.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++ fillOps (entSoft nex s k) :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ hop)))
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
      refine hS'.noParReach (fun r h => h.1 rfl) hU hρ hreach hg (i := i) (Or.inl ?_) (hQ k b0 hb0 op hop r hr) hz
        hbz
      rw [List.head?_drop]
      simp only [hi, Option.map_some, Option.getD_some]
      exact hr
  · exact hPd k op r z bz hreach hop hr hz hbz

/-! ## (REQ-PAR) from `StOK` -/

/-- **(REQ-PAR) from `StOK`**: a request op stands at the head block of an open call, and that block has no
parameter (`CallShape.head`). -/
theorem reqPar_of_ok {s : GenSf TM} (hok : StOK s) :
    ∀ k b0, HoonMap.get s.g.blocks k = some b0 → ∀ op ∈ reqOps s.soft k,
      ∀ r ∈ aliasReads (renPole (unproxy s.g.cond) op), r ∉ b0.par.map (unproxy s.g.cond) := by
  intro k b0 hb0 op hop r _
  obtain ⟨o, c, hc, e⟩ := reqOps_head hop
  obtain ⟨b, hb, hp, _⟩ := (hok.dom.shape o c hc).head
  rw [e, hb0] at hb
  cases hb
  rw [hp]
  simp

/-- The head of an open soft call is not the label 0 (`CallShape.pos`). -/
theorem head_ne_zero_of_ok {s : GenSf TM} (hok : StOK s) :
    ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ 0 := fun o c hc => by
  have := (hok.dom.shape o c hc).pos
  omega

/-- **THE END DERIVATION OF `psrc` from `StOK`**: (REQ-PAR) and "no head at the label 0" paid by `StOK`. -/
theorem preViewN_psrcOK {nex : NextL LS} {s : GenSf TM} (hok : StOK s) (hL : LiveEnd nex s)
    (hU : OnceAll (preViewN nex s)) (hth : nex.th.args = []) (hT : TermOK s.g)
    (hb : (HoonMap.get s.g.blocks nex.th.there).isSome = true)
    (hPd : ∀ k op r z bz, ¬ GFrom (preViewN nex s) 0 k → op ∈ reqOps s.soft k →
      r ∈ aliasReads (renPole (unproxy s.g.cond) op) → GFrom (preViewN nex s) k z → preViewN nex s z = some bz →
      r ∉ bz.par) :
    ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
      GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par :=
  preViewN_psrcR hL hU hth hT hb (head_ne_zero_of_ok hok) (reqPar_of_ok hok) hPd

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.Scope.sepReach
#print axioms Formalization.SkaModel.Total.Scope.downReach
#print axioms Formalization.SkaModel.Total.gInv_of_scope_dead
#print axioms Formalization.SkaModel.Total.preViewN_gInvR
#print axioms Formalization.SkaModel.Total.preView_gInvR
#print axioms Formalization.SkaModel.Total.preViewN_psrcR
#print axioms Formalization.SkaModel.Total.reqPar_of_ok
#print axioms Formalization.SkaModel.Total.preViewN_psrcOK
