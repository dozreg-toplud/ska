import proofs.Total.PreWire
import proofs.Total.KerfGraph
import proofs.Total.KerfShape
import proofs.Sound.Run.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step of `+kerf` is a theorem

`KerfMid` (`PreWire.lean`): behind the walk of `+compile-unary`, `+kerf` takes `PreOpt` of what the walk hands
back to `MidOpt` of its own state.  Here it is proved (`kerfMid`), so
`OptInvX` of the instance needs only that the walk gives `PreOpt` (`optInvX_of_walkPre`).

The proof: `kerf_sh` (`KerfShape.lean`) says what `+kerf` leaves in the state; with it the graph behind `+kerf`,
proxies read as their bases, is the view of `PreOpt` with other prefixes and the entry moved from 0 to the block
of `+kerf` (`Pref`), and `pref_inv` (`KerfGraph.lean`) carries the four path clauses over.  The clauses that are
no path clauses come from (TERM) of the state behind `+kerf` and from the local clauses of `PreOpt`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Lazy

/-- The prefixes of the view: the fill of the sure need at 0, of the entries at their blocks; nothing at the
label `o` (where the view has no block). -/
def pvOf (nex : NextL LS) (o k : Nat) : List Pole :=
  if k = 0 then fillOps (flattenNeed nex.laz.sure.ned) else if k = o then [] else fillOps (entRegs nex k)

theorem dsts_fillOps (l : List Nat) : dsts (fillOps l) = l := dsts_imms l

theorem renFin_nolti {u : Nat → Nat} {f : Termin} (h : ∀ n s z o, f ≠ Termin.lti n s z o) :
    ∀ n s z o, renFin u f ≠ Termin.lti n s z o := by
  intro n s z o e
  cases f with
  | lti n' s' z' o' => exact h _ _ _ _ rfl
  | _ => simp [renFin] at e

theorem filter_flatMap_sublist {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ l : List α, ((l.filter p).flatMap f).Sublist (l.flatMap f)
  | [] => List.Sublist.refl _
  | a :: l => by
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.flatMap_cons, List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl _) (filter_flatMap_sublist p f l)
    · rw [List.filter_cons_of_neg h, List.flatMap_cons]
      exact (filter_flatMap_sublist p f l).trans (List.sublist_append_right _ _)

theorem mem_entRegsL {es : List (LazyEnt LS)} {k x : Nat} :
    x ∈ entRegsL es k ↔ ∃ e ∈ es, e.o = k ∧ x ∈ flattenNeed e.sure.ned := by
  simp only [entRegsL, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, hk⟩, hx⟩; exact ⟨e, he, hk, hx⟩
  · rintro ⟨e, he, hk, hx⟩; exact ⟨e, ⟨he, hk⟩, hx⟩

theorem entRegsL_none {es : List (LazyEnt LS)} {k : Nat} (h : ∀ e ∈ es, e.o ≠ k) : entRegsL es k = [] := by
  cases hl : entRegsL es k with
  | nil => rfl
  | cons x l =>
    have : x ∈ entRegsL es k := by rw [hl]; exact List.mem_cons_self
    obtain ⟨e, he, hk, -⟩ := mem_entRegsL.1 this
    exact absurd hk (h e he)

theorem unproxy_none {c : TM (Nat × List Nat)} {x : Nat} (h : HoonMap.get c x = none) : unproxy c x = x := by
  simp [unproxy, h]

/-- **The step of `+kerf` (`KerfMid`) is a theorem.** -/
theorem kerfMid : KerfMid := by
  intro env snd nm nex s1 o sub s2 hsnd hh hc hx e1 hP e2
  obtain ⟨nex', s1', e1', post⟩ := runBodyM_ret hsnd hh hc hx
  rw [e1] at e1'; cases e1'
  have hs1 : NoPart s1 := fun l => by rw [(unary_noSoft e1 e2).2.1]; exact HoonMap.get_empty l
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  obtain ⟨p, g2, eq, kR, hp, -, -, -⟩ := kerf_retF (nex := nex) post.need.look0L post.need.regsL
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).2.1.blk)
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).1) post.th.hop
  have e2' : kerfS nex s1 = some (p, ⟨g2, s1.soft, s1.sofp⟩) := by
    rw [kerfS_lift nex s1 hs1]; simp [Comp.liftS, eq]
  rw [e2] at e2'; cases e2'
  cases hp
  have T2 : TermOK g2 := kR.keep.term T1
  obtain ⟨-, P, FA, hW⟩ := kerf_sh eq hd1 (fun k e hk => (hP.regs.2.2 k e hk).1)
  show MidOpt g2 s1.g.bo s1.g.re
  -- labels
  have lab : ∀ k b, HoonMap.get s1.g.blocks k = some b → 0 < k ∧ k < s1.g.bo := T1.loc.lab
  have hbo : 0 < s1.g.bo := T1.loc.pos
  have noO : HoonMap.get s1.g.blocks s1.g.bo = none := by
    cases h : HoonMap.get s1.g.blocks s1.g.bo with
    | none => rfl
    | some b => have := (lab _ b h).2; omega
  have no0 : HoonMap.get s1.g.blocks 0 = none := by
    cases h : HoonMap.get s1.g.blocks 0 with
    | none => rfl
    | some b => have := (lab _ b h).1; omega
  have tb : ∀ t, (HoonMap.get s1.g.blocks t).isSome = true → t ≠ 0 ∧ t ≠ s1.g.bo := fun t ht => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
    have := lab t b hb
    exact ⟨by omega, by omega⟩
  have thblk : (HoonMap.get s1.g.blocks nex.th.there).isSome = true :=
    post.th.blk.resolve_left (by rw [hd1]; exact Bool.false_ne_true)
  have thfix : ∀ u : Nat → Nat, renJmp u nex.th = nex.th := by
    intro u
    have ha := post.th.args
    cases hth : nex.th with
    | mk args there =>
      rw [hth] at ha
      have ha' : args = [] := ha
      subst ha'
      rfl
  -- the blocks behind `+kerf`
  have blk2 : ∀ k, HoonMap.get g2.blocks k =
      if k = s1.g.bo then some (addB (P k) ⟨[], [], Termin.hop nex.th⟩)
      else (HoonMap.get s1.g.blocks k).map (addB (P k)) := by
    intro k
    rw [hW.blocks k]
    show (HoonMap.get (HoonMap.put s1.g.blocks s1.g.bo _) k).map _ = _
    rw [HoonMap.get_put]
    by_cases hk : k = s1.g.bo <;> simp [hk]
  -- `cond` behind `+kerf`
  have cond2 : ∀ x, x < s1.g.re → HoonMap.get g2.cond x = HoonMap.get s1.g.cond x := by
    intro x hx
    cases hc1 : HoonMap.get s1.g.cond x with
    | some e => exact hW.condOld x e hc1
    | none =>
      cases hc2 : HoonMap.get g2.cond x with
      | none => rfl
      | some e =>
        rcases hW.condNew x e hc2 with h1 | ⟨h1, -⟩
        · have h1' : HoonMap.get s1.g.cond x = some e := h1
          rw [hc1] at h1'; cases h1'
        · have h1' : s1.g.re + 1 ≤ x := h1
          omega
  have rho : ∀ x, x < s1.g.re → unproxy g2.cond x = unproxy s1.g.cond x := fun x hx => unproxy_congr (cond2 x hx)
  have rho1_lt : ∀ x, x < s1.g.re → unproxy s1.g.cond x < s1.g.re := by
    intro x hx
    cases h : HoonMap.get s1.g.cond x with
    | none => rw [unproxy_none h]; exact hx
    | some e =>
      have : unproxy s1.g.cond x = e.1 := by simp [unproxy, h]
      rw [this]; exact (hP.regs.2.2 x e h).2
  have subfix : unproxy g2.cond s1.g.re = s1.g.re := by
    refine unproxy_none ?_
    cases hc2 : HoonMap.get g2.cond s1.g.re with
    | none => rfl
    | some e =>
      rcases hW.condNew _ e hc2 with h1 | ⟨h1, -⟩
      · have := (hP.regs.2.2 _ e h1).1; omega
      · have h1' : s1.g.re + 1 ≤ s1.g.re := h1
        omega
  -- the registers of the old blocks
  have parlt : ∀ k b, HoonMap.get s1.g.blocks k = some b → ∀ x ∈ b.par, x < s1.g.re := fun k b h x hx =>
    hP.regs.1 k b h x (List.mem_append_left _ hx)
  have bodylt : ∀ k b, HoonMap.get s1.g.blocks k = some b → ∀ op ∈ b.body, ∀ x ∈ poleRegs op, x < s1.g.re :=
    fun k b h op hop x hx => hP.regs.2.1 k b h x (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, hx⟩))
  have finlt : ∀ k b, HoonMap.get s1.g.blocks k = some b → ∀ x ∈ finRegs b.fin, x < s1.g.re := fun k b h x hx =>
    hP.regs.2.1 k b h x (List.mem_append_right _ hx)
  have ren2 : ∀ k b, HoonMap.get s1.g.blocks k = some b → renBlob (unproxy g2.cond) (addB (P k) b) =
      ⟨b.par.map (unproxy s1.g.cond),
        (P k).map (renPole (unproxy g2.cond)) ++ b.body.map (renPole (unproxy s1.g.cond)),
        renFin (unproxy s1.g.cond) b.fin⟩ := by
    intro k b h
    simp only [renBlob, addB, List.map_append]
    rw [List.map_congr_left (fun x hx => rho x (parlt k b h x hx)),
      List.map_congr_left (fun op hop => renPole_congr _ _ op (fun x hx => rho x (bodylt k b h op hop x hx))),
      renFin_congr _ _ b.fin (fun x hx => rho x (finlt k b h x hx))]
  -- the registers of the need
  have needlt : ∀ x ∈ needRegs nex, x < s1.g.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact post.need.regs.2 x hx
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
      exact (post.need.ents.1 e he).regs.2 x hxe
  have needfix : ∀ x ∈ needRegs nex, unproxy g2.cond x = x := fun x hx => by
    rw [rho x (needlt x hx)]; exact unproxy_none (hP.need.2 x hx)
  have RAsub : ∀ k x, x ∈ (if k = s1.g.bo then flattenNeed nex.laz.sure.ned else []) ++ entRegsL nex.laz.ents k →
      x ∈ needRegs nex := by
    intro k x hx
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hk : k = s1.g.bo
      · rw [ite_eq_left hk] at hx; exact List.mem_append_left _ hx
      · rw [ite_eq_right hk] at hx; cases hx
    · obtain ⟨e, he, -, hxe⟩ := mem_entRegsL.1 hx
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hxe⟩)
  have dfix : ∀ k x, x ∈ dsts (P k) → unproxy g2.cond x = x := by
    intro k x hx
    rcases List.mem_append.1 ((hW.perm k).subset hx) with h1 | h1
    · exact needfix x (RAsub k x h1)
    · exact unproxy_none (hW.fresh k x h1).2.2
  have dpk : ∀ k, dsts ((P k).map (renPole (unproxy g2.cond))) = dsts (P k) := fun k => by
    rw [dsts_ren]; exact map_fix (dfix k)
  -- the entries are at blocks
  have entblk : ∀ e ∈ nex.laz.ents, (HoonMap.get s1.g.blocks e.o).isSome = true := fun e he =>
    (((post.need.tag e he).1 (hs1 e.o)).2.1.blk).resolve_left (by rw [hd1]; exact Bool.false_ne_true)
  have ent0 : entRegsL nex.laz.ents 0 = [] := entRegsL_none fun e he => (tb _ (entblk e he)).1
  have entO : entRegsL nex.laz.ents s1.g.bo = [] := entRegsL_none fun e he => (tb _ (entblk e he)).2
  have RAeq : ∀ k x, x ∈ (if swL s1.g.bo k = s1.g.bo then flattenNeed nex.laz.sure.ned else []) ++
      entRegsL nex.laz.ents (swL s1.g.bo k) ↔ x ∈ dsts (pvOf nex s1.g.bo k) := by
    intro k x
    unfold pvOf
    by_cases h0 : k = 0
    · subst h0
      rw [swL_zero, ite_eq_left rfl, ite_eq_left rfl, entO, List.append_nil, dsts_fillOps]
    · by_cases hko : k = s1.g.bo
      · subst hko
        rw [swL_self, ite_eq_right (by omega), ent0, ite_eq_right h0, ite_eq_left rfl]
        simp [dsts_nil]
      · rw [swL_other h0 hko, ite_eq_right hko, ite_eq_right h0, ite_eq_right hko, dsts_fillOps, List.nil_append]
        rfl
  -- what the view defines is below `re-gen`
  have vdef : ∀ x, GDefd (preView nex s1) x → x < s1.g.re := by
    rintro x ⟨k, b, hb, hx⟩
    unfold preView at hb
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hb
      cases hb
      have hx' : x ∈ ([] : List Nat) ++ dsts (fillOps (flattenNeed nex.laz.sure.ned)) := hx
      rw [List.nil_append, dsts_fillOps] at hx'
      exact post.need.regs.2 x hx'
    · rw [ite_eq_right hk] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      rcases mem_blockDefs.1 hx with h1 | h1 | h1
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
        exact rho1_lt y (parlt k b0 hb0 y hy)
      · rw [dsts_fillOps] at h1
        exact needlt x (List.mem_append_right _ (by
          obtain ⟨e, he, -, hxe⟩ := mem_entRegsL.1 h1
          exact List.mem_flatMap.2 ⟨e, he, hxe⟩))
      · rw [dsts_ren] at h1
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
        obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hy
        exact rho1_lt y (bodylt k b0 hb0 op hop y (aliasDst_mem hd))
  have pvdef : ∀ k x, x ∈ dsts (pvOf nex s1.g.bo k) → GDefd (preView nex s1) x := by
    intro k x hx
    unfold pvOf at hx
    by_cases h0 : k = 0
    · rw [ite_eq_left h0] at hx
      refine ⟨0, ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩, by simp [preView], ?_⟩
      show x ∈ ([] : List Nat) ++ dsts (fillOps (flattenNeed nex.laz.sure.ned))
      rw [List.nil_append]; exact hx
    · by_cases hko : k = s1.g.bo
      · rw [ite_eq_right h0, ite_eq_left hko] at hx; cases hx
      · rw [ite_eq_right h0, ite_eq_right hko] at hx
        have hx' : x ∈ entRegsL nex.laz.ents k := by rw [dsts_fillOps] at hx; exact hx
        obtain ⟨e, he, hek, -⟩ := mem_entRegsL.1 hx'
        obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp (entblk e he)
        rw [hek] at hb0
        refine ⟨k, ⟨b0.par.map (unproxy s1.g.cond),
          fillOps (entRegs nex k) ++ b0.body.map (renPole (unproxy s1.g.cond)), renFin (unproxy s1.g.cond) b0.fin⟩,
          by simp only [preView, ite_eq_right h0, hb0, Option.map_some], ?_⟩
        exact mem_blockDefs.2 (Or.inr (Or.inl hx))
  have RAnd : ∀ k, ((if k = s1.g.bo then flattenNeed nex.laz.sure.ned else []) ++ entRegsL nex.laz.ents k ++
      FA k).Nodup := by
    intro k
    rw [List.nodup_append]
    refine ⟨?_, hW.fnd k, fun x hx y hy e => ?_⟩
    · refine hP.need.1.sublist (List.Sublist.append ?_ (filter_flatMap_sublist _ _ _))
      by_cases hk : k = s1.g.bo
      · rw [ite_eq_left hk]; exact List.Sublist.refl _
      · rw [ite_eq_right hk]; exact List.nil_sublist _
    · have h1 := needlt x (RAsub k x hx)
      have h2 : s1.g.re + 1 ≤ y := (hW.fresh k y hy).1
      omega
  -- the graph behind `+kerf`, block by block
  have kraw : ∀ k b', unpG g2 k = some b' → ∃ b0, ((k = s1.g.bo ∧ b0 = ⟨[], [], Termin.hop nex.th⟩) ∨
      (k ≠ s1.g.bo ∧ HoonMap.get s1.g.blocks k = some b0)) ∧ HoonMap.get g2.blocks k = some (addB (P k) b0) ∧
      b' = renBlob (unproxy g2.cond) (addB (P k) b0) := by
    intro k b' hb
    obtain ⟨b'', hb'', rfl⟩ := Option.map_eq_some_iff.mp hb
    have h2 := blk2 k
    rw [hb''] at h2
    by_cases hk : k = s1.g.bo
    · rw [ite_eq_left hk] at h2
      cases h2
      exact ⟨_, Or.inl ⟨hk, rfl⟩, hb'', rfl⟩
    · rw [ite_eq_right hk] at h2
      obtain ⟨b0, hb0, e⟩ := Option.map_eq_some_iff.mp h2.symm
      subst e
      exact ⟨b0, Or.inr ⟨hk, hb0⟩, hb'', rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- par
    intro k b' hb
    obtain ⟨b0, hk, -, rfl⟩ := kraw k b' hb
    show (b0.par.map (unproxy g2.cond)).Nodup
    rcases hk with ⟨-, rfl⟩ | ⟨-, hb0⟩
    · exact List.nodup_nil
    · have : b0.par.map (unproxy g2.cond) = b0.par := map_fix fun x hx => by
        rw [rho x (parlt k b0 hb0 x hx)]
        exact unproxy_none (hP.proxy.1 k b0 hb0 x (List.mem_append_left _ hx))
      rw [this]; exact hP.par k b0 hb0
  · -- two
    intro k b' j hb htw hj
    obtain ⟨b0, hk, -, rfl⟩ := kraw k b' hb
    have htw' : twoWay (renFin (unproxy g2.cond) b0.fin) = true := htw
    have hj' : j ∈ getJmps (renFin (unproxy g2.cond) b0.fin) := hj
    rw [twoWay_ren] at htw'
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
    rcases hk with ⟨-, rfl⟩ | ⟨-, hb0⟩
    · cases htw'
    · have := hP.two k b0 j0 hb0 htw' hj0
      simp [renJmp, this]
  · -- arity
    intro k b' j b2' hb hj hb2
    obtain ⟨b0, hk, -, rfl⟩ := kraw k b' hb
    have hj' : j ∈ getJmps (renFin (unproxy g2.cond) b0.fin) := hj
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨bt, hkt, -, rfl⟩ := kraw _ b2' hb2
    show (j0.args.map _).length = (bt.par.map _).length
    rw [List.length_map, List.length_map]
    rcases hk with ⟨-, rfl⟩ | ⟨-, hb0⟩
    · have hj0' : j0 = nex.th := by simpa [getJmps] using hj0
      subst hj0'
      rcases hkt with ⟨hkt, -⟩ | ⟨-, hbt⟩
      · exact absurd hkt (tb _ thblk).2
      · exact hP.th bt hbt
    · rcases hkt with ⟨hkt, -⟩ | ⟨-, hbt⟩
      · exact absurd hkt (tb _ ((T1.loc.fin k b0 hb0).tgt _ (getJmps_targets (j := j0) hj0))).2
      · exact hP.arity k b0 j0 bt hb0 hj0 hbt
  · -- nolti
    intro k b' hb
    obtain ⟨b0, -, h2, rfl⟩ := kraw k b' hb
    exact renFin_nolti (T2.loc.fin k _ h2).nolti
  · -- closed
    intro k b' j hb hj
    obtain ⟨b0, -, h2, rfl⟩ := kraw k b' hb
    have hj' : j ∈ getJmps (renFin (unproxy g2.cond) b0.fin) := hj
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
    have := (T2.loc.fin k _ h2).tgt _ (getJmps_targets (fin := (addB (P k) b0).fin) (j := j0) hj0)
    obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp this
    show (unpG g2 j0.there).isSome = true
    unfold unpG
    rw [hbt]; rfl
  · -- rank
    obtain ⟨rank, hr⟩ := T2.acyc
    refine ⟨rank, fun k b' j hb hj => ?_⟩
    obtain ⟨b0, -, h2, rfl⟩ := kraw k b' hb
    have hj' : j ∈ getJmps (renFin (unproxy g2.cond) b0.fin) := hj
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
    exact hr k _ h2 _ (getJmps_targets (fin := (addB (P k) b0).fin) (j := j0) hj0)
  · -- the path clauses: the prefix-replacement lemma
    refine pref_inv (pv := pvOf nex s1.g.bo)
      (pk := fun k => (P (swL s1.g.bo k)).map (renPole (unproxy g2.cond))) ?_ hP.view
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- blk
      intro k b hb
      unfold preView at hb
      by_cases hk : k = 0
      · subst hk
        rw [ite_eq_left rfl] at hb
        cases hb
        refine ⟨[], by simp [pvOf], ?_⟩
        show unpG g2 (swL s1.g.bo 0) = some ⟨[], (P (swL s1.g.bo 0)).map _ ++ [], Termin.hop nex.th⟩
        rw [swL_zero]
        unfold unpG
        rw [blk2, ite_eq_left rfl]
        simp [renBlob, addB, renFin, thfix]
      · rw [ite_eq_right hk] at hb
        obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hko : k ≠ s1.g.bo := fun e => by rw [e, noO] at hb0; cases hb0
        refine ⟨b0.body.map (renPole (unproxy s1.g.cond)), by simp [pvOf, hk, hko], ?_⟩
        show unpG g2 (swL s1.g.bo k) = some ⟨b0.par.map (unproxy s1.g.cond),
          (P (swL s1.g.bo k)).map (renPole (unproxy g2.cond)) ++ b0.body.map (renPole (unproxy s1.g.cond)),
          renFin (unproxy s1.g.cond) b0.fin⟩
        rw [swL_other hk hko]
        unfold unpG
        rw [blk2, ite_eq_right hko, hb0]
        show some (renBlob (unproxy g2.cond) (addB (P k) b0)) = _
        rw [ren2 k b0 hb0]
    · -- non
      intro k hk
      unfold preView at hk
      by_cases h0 : k = 0
      · rw [ite_eq_left h0] at hk; cases hk
      · rw [ite_eq_right h0] at hk
        have hb0 : HoonMap.get s1.g.blocks k = none := by
          cases h : HoonMap.get s1.g.blocks k with
          | none => rfl
          | some b => rw [h] at hk; cases hk
        by_cases hko : k = s1.g.bo
        · subst hko
          rw [swL_self]
          unfold unpG
          rw [blk2, ite_eq_right (by omega), no0]; rfl
        · rw [swL_other h0 hko]
          unfold unpG
          rw [blk2, ite_eq_right hko, hb0]; rfl
    · -- tgt
      intro k b j hb hj
      unfold preView at hb
      by_cases hk : k = 0
      · rw [ite_eq_left hk] at hb
        cases hb
        have hj' : j = nex.th := by simpa [getJmps] using hj
        subst hj'
        exact tb _ thblk
      · rw [ite_eq_right hk] at hb
        obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hj' : j ∈ getJmps (renFin (unproxy s1.g.cond) b0.fin) := hj
        rw [getJmps_ren] at hj'
        obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
        exact tb _ ((T1.loc.fin k b0 hb0).tgt _ (getJmps_targets (j := j0) hj0))
    · -- keep
      intro k x hx
      show x ∈ dsts ((P (swL s1.g.bo k)).map (renPole (unproxy g2.cond)))
      rw [dpk]
      exact (hW.perm _).symm.subset (List.mem_append_left _ ((RAeq k x).2 hx))
    · -- nd
      intro k
      show (dsts ((P (swL s1.g.bo k)).map (renPole (unproxy g2.cond)))).Nodup
      rw [dpk]
      exact (hW.perm _).nodup_iff.mpr (RAnd _)
    · -- new
      intro k x hx
      have hx' : x ∈ dsts ((P (swL s1.g.bo k)).map (renPole (unproxy g2.cond))) := hx
      rw [dpk] at hx'
      rcases List.mem_append.1 ((hW.perm _).subset hx') with h1 | h1
      · exact Or.inl ((RAeq k x).1 h1)
      · refine Or.inr fun hd => ?_
        have := vdef x hd
        have h2 : s1.g.re + 1 ≤ x := (hW.fresh _ x h1).1
        omega
    · -- uniq
      intro k k' x hx hx' hnd
      have h1 : x ∈ dsts ((P (swL s1.g.bo k)).map (renPole (unproxy g2.cond))) := hx
      have h2 : x ∈ dsts ((P (swL s1.g.bo k')).map (renPole (unproxy g2.cond))) := hx'
      rw [dpk] at h1 h2
      rcases List.mem_append.1 ((hW.perm _).subset h1) with h1 | h1
      · exact absurd (pvdef k x ((RAeq k x).1 h1)) hnd
      · rcases List.mem_append.1 ((hW.perm _).subset h2) with h2 | h2
        · exact absurd (pvdef k' x ((RAeq k' x).1 h2)) hnd
        · exact swL_inj (hW.uniq _ _ x h1 h2)
    · -- rd
      intro k
      refine RdP.ren _ (fun x hx => ?_) (hW.rd _)
      show unproxy g2.cond x = s1.g.re
      rcases hx with rfl | ⟨t, ht⟩
      · exact subfix
      · simp [unproxy, ht]
    · -- src
      refine ⟨fun hd => by have := vdef _ hd; omega, fun k hk => ?_⟩
      have h1 : s1.g.re ∈ dsts ((P (swL s1.g.bo k)).map (renPole (unproxy g2.cond))) := hk
      rw [dpk] at h1
      rcases List.mem_append.1 ((hW.perm _).subset h1) with h1 | h1
      · have := needlt _ (RAsub _ _ h1); omega
      · have h2 : s1.g.re + 1 ≤ s1.g.re := (hW.fresh _ _ h1).1
        omega

/-- **(OPT-INV) of the instance from "the walk gives `PreOpt`" and (SOFT-RET)**: `KerfMid` is no premise any
more. -/
theorem optInvX_of_walkPre {M : Type → Type → Type} [Ana.Treap M] {R : Type} (hW : WalkPre) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) : OptInvX M R lib :=
  optInvX_of_walk hW kerfMid hsoft

end Formalization.SkaModel.Total
