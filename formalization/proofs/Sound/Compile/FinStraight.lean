import proofs.Sound.Compile.FinInput
import proofs.Sound.Compile.FinExec
import proofs.Sound.Compile.FinBake

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (STRAIGHT): `+to-straight` keeps the run

`straight_law_of`: the law `StraightLaw` of `Fin.lean`, as stated there, for ANY blocks `g` on which
`+to-straight` returns, under four facts about them:
* the registers of the need are distinct;
* none of them is a key of `cond.gen` (D2 of `DoneLeaves`);
* no terminator has the label 0 among its targets (D4), nor the label `o` (D3).

The chain, from the straight to the open code:
1. `execEntry_runFrom` (`FinExec.lean`): `execBlob` of the straight is `runFrom` on its blocks from the label 0;
2. `chase_entry` (`FinHop.lean`): the chased blocks run as the unchased ones, both read through `ρ ∘ unproxy`;
3. `runFrom_ren` (`FinRen.lean`): the injective `ρ` comes off, the stores being related by `ρ` (`entry_ren`: the
   arguments in the registers `0, 1, ..` are the fill of the need, renamed);
4. `move_entry`: the block `o` at the label 0 is the block `o`, and no jump comes back to either label.

`straight_law` is the instance at the states of a compile (`MemberSteps`, no pessimized shape), from
`S.doneLeaves`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Two renamings, one after the other -/

theorem renJmp_comp (f g : Nat → Nat) (j : Jmp) : renJmp (f ∘ g) j = renJmp f (renJmp g j) := by
  have e : (Option.map f ∘ Option.map g) = Option.map (f ∘ g) := by funext a; cases a <;> rfl
  show (⟨j.args.map (Option.map (f ∘ g)), j.there⟩ : Jmp) =
    ⟨(j.args.map (Option.map g)).map (Option.map f), j.there⟩
  rw [List.map_map, e]

theorem renPole_comp (f g : Nat → Nat) (p : Pole) : renPole (f ∘ g) p = renPole f (renPole g p) := by
  cases p <;> simp only [renPole, List.map_map, Function.comp_apply]

theorem renFin_comp (f g : Nat → Nat) (t : Termin) : renFin (f ∘ g) t = renFin f (renFin g t) := by
  cases t <;> simp only [renFin, renJmp_comp, List.map_map, Function.comp_apply]

theorem renBlob_comp (f g : Nat → Nat) (b : Blob) : renBlob (f ∘ g) b = renBlob f (renBlob g b) := by
  have e : renPole f ∘ renPole g = renPole (f ∘ g) := by funext p; exact (renPole_comp f g p).symm
  show (⟨b.par.map (f ∘ g), b.body.map (renPole (f ∘ g)), renFin (f ∘ g) b.fin⟩ : Blob) =
    ⟨(b.par.map g).map f, (b.body.map (renPole g)).map (renPole f), renFin f (renFin g b.fin)⟩
  rw [List.map_map, List.map_map, renFin_comp, e]

/-! ## 2. The store at the entry -/

/-- The registers `l` loaded with the values `v`, in order. -/
def putsL : List Nat → List Noun → Regs → Regs
  | r :: rs, v :: vs, m => putsL rs vs (HoonMap.put m r (some v))
  | _, _, m => m

theorem putsL_append : ∀ (l1 : List Nat) (v1 : List Noun) (l2 : List Nat) (v2 : List Noun) (m : Regs),
    l1.length = v1.length → putsL (l1 ++ l2) (v1 ++ v2) m = putsL l2 v2 (putsL l1 v1 m)
  | [], [], _, _, _, _ => rfl
  | r :: l1, v :: v1, l2, v2, m, h =>
    putsL_append l1 v1 l2 v2 _ (by simp only [List.length_cons] at h; omega)
  | [], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega

/-- **The fill of a need is its registers loaded with the split of the subject**, in the order of
`+flatten-need`. -/
theorem fill_putsL : ∀ (ned : Need) (subj : Noun) (vals : List Noun) (m0 m : Regs),
    split (needToOrd ned) subj = some vals → fillNeed whole ned subj m0 = some m →
    m = putsL (flattenNeed ned) vals m0 ∧ (flattenNeed ned).length = vals.length
  | Need.none, subj, vals, m0, m, hs, hf => by
    have hs' : some [] = some vals := hs
    have hf' : some m0 = some m := hf
    cases hs'; cases hf'; exact ⟨rfl, rfl⟩
  | Need.this r, subj, vals, m0, m, hs, hf => by
    have hs' : some [subj] = some vals := hs
    have hf' : some (HoonMap.put m0 r (some subj)) = some m := hf
    cases hs'; cases hf'; exact ⟨rfl, rfl⟩
  | Need.pair p q, Noun.atom _, vals, m0, m, hs, hf => by cases hf
  | Need.pair p q, Noun.cell a b, vals, m0, m, hs, hf => by
    have hs' : (split (needToOrd p) a).bind (fun x => (split (needToOrd q) b).bind fun y => some (x ++ y)) =
      some vals := hs
    have hf' : (fillNeed whole p a m0).bind (fillNeed whole q b) = some m := hf
    cases e1 : split (needToOrd p) a with
    | none => rw [e1] at hs'; cases hs'
    | some va =>
      rw [e1] at hs'
      cases e2 : split (needToOrd q) b with
      | none => rw [e2] at hs'; cases hs'
      | some vb =>
        rw [e2] at hs'
        have hs2 : some (va ++ vb) = some vals := hs'
        cases hs2
        cases e3 : fillNeed whole p a m0 with
        | none => rw [e3] at hf'; cases hf'
        | some m1 =>
          rw [e3] at hf'
          have hf2 : fillNeed whole q b m1 = some m := hf'
          obtain ⟨k1, l1⟩ := fill_putsL p a va m0 m1 e1 e3
          obtain ⟨k2, l2⟩ := fill_putsL q b vb m1 m e2 hf2
          subst k1
          refine ⟨?_, ?_⟩
          · show m = putsL (flattenNeed p ++ flattenNeed q) (va ++ vb) m0
            rw [putsL_append _ _ _ _ _ l1]
            exact k2
          · show (flattenNeed p ++ flattenNeed q).length = (va ++ vb).length
            rw [List.length_append, List.length_append, l1, l2]
  | Need.both r h t, Noun.atom _, vals, m0, m, hs, hf => by cases hf
  | Need.both r h t, Noun.cell a b, vals, m0, m, hs, hf => by
    have hs' : (split (needToOrd h) a).bind (fun x => (split (needToOrd t) b).bind fun y =>
      some (Noun.cell a b :: (x ++ y))) = some vals := hs
    have hf' : (fillNeed whole h a (HoonMap.put m0 r (some (Noun.cell a b)))).bind (fillNeed whole t b) = some m := hf
    cases e1 : split (needToOrd h) a with
    | none => rw [e1] at hs'; cases hs'
    | some va =>
      rw [e1] at hs'
      cases e2 : split (needToOrd t) b with
      | none => rw [e2] at hs'; cases hs'
      | some vb =>
        rw [e2] at hs'
        have hs2 : some (Noun.cell a b :: (va ++ vb)) = some vals := hs'
        cases hs2
        cases e3 : fillNeed whole h a (HoonMap.put m0 r (some (Noun.cell a b))) with
        | none => rw [e3] at hf'; cases hf'
        | some m1 =>
          rw [e3] at hf'
          have hf2 : fillNeed whole t b m1 = some m := hf'
          obtain ⟨k1, l1⟩ := fill_putsL h a va _ m1 e1 e3
          obtain ⟨k2, l2⟩ := fill_putsL t b vb m1 m e2 hf2
          subst k1
          refine ⟨?_, ?_⟩
          · show m = putsL (flattenNeed h ++ flattenNeed t) (va ++ vb) (HoonMap.put m0 r (some (Noun.cell a b)))
            rw [putsL_append _ _ _ _ _ l1]
            exact k2
          · show (r :: (flattenNeed h ++ flattenNeed t)).length = (Noun.cell a b :: (va ++ vb)).length
            rw [List.length_cons, List.length_cons, List.length_append, List.length_append, l1, l2]
  | Need.lax g r h t, subj, vals, m0, m, hs, hf => by
    cases subj <;> cases hs

theorem regsFrom_putsL : ∀ (vals : List Noun) (k : Nat) (out : Regs),
    SkaModel.regsFrom k vals out = putsL (List.range' k vals.length) vals out
  | [], _, _ => rfl
  | v :: vs, k, out => by
    show SkaModel.regsFrom (k + 1) vs (HoonMap.put out k (some v)) = _
    rw [regsFrom_putsL vs (k + 1)]
    rfl

theorem putsL_ren {ρ : Nat → Nat} (hi : Inj ρ) : ∀ (l : List Nat) (v : List Noun) (m m' : Regs),
    RenRel ρ m m' → RenRel ρ (putsL l v m) (putsL (l.map ρ) v m')
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | r :: l, v :: vs, _, _, h => putsL_ren hi l vs _ _ (RenRel.put hi h r (some v))

/-- **The store at the entry of the straight is the fill of the need, renamed.** -/
theorem entry_ren {ρ : Nat → Nat} (hi : Inj ρ) {ned : Need} {subj : Noun} {vals : List Noun} {m : Regs}
    (hmap : (flattenNeed ned).map ρ = List.range' 0 (flattenNeed ned).length)
    (hsp : split (needToOrd ned) subj = some vals) (hf : fillNeed whole ned subj HoonMap.empty = some m) :
    RenRel ρ m (SkaModel.regsOf vals) := by
  obtain ⟨k, l⟩ := fill_putsL ned subj vals _ m hsp hf
  subst k
  have e : (SkaModel.regsOf vals : Regs) = putsL ((flattenNeed ned).map ρ) vals HoonMap.empty := by
    show SkaModel.regsFrom 0 vals HoonMap.empty = _
    rw [regsFrom_putsL, hmap, l]
  rw [e]
  exact putsL_ren hi _ _ _ _ (fun r => by rw [HoonMap.get_empty, HoonMap.get_empty])

/-! ## 3. The block `o` at the label 0 -/

/-- **The open code from `o` is the code with the block `o` moved to 0, from 0**, when no terminator has 0 or `o`
among its targets. -/
theorem move_entry (O : Oracle σ) (scry : Noun) {g : Gen TM} {o : Nat} {start : Blob} {R1 : TM Blob}
    (hs : HoonMap.get g.blocks o = some start)
    (hR1 : ∀ k, HoonMap.get R1 k =
      (HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map (renBlob (unproxy g.cond)))
    (htgt0 : ∀ k b, HoonMap.get g.blocks k = some b → 0 ∉ finTargets b.fin)
    (hback : ∀ k b, HoonMap.get g.blocks k = some b → o ∉ finTargets b.fin)
    (st : σ) (m : Regs) (tr : Trace) :
    runFrom O (unpM g) [] scry st m tr (jmp0 o) = runFrom O R1 [] scry st m tr (jmp0 0) := by
  have hC : ∀ k b, HoonMap.get (unpM g) k = some b → ∀ t ∈ finTargets b.fin, t ≠ 0 ∧ t ≠ o := by
    intro k b hb t ht
    rw [get_unpM] at hb
    cases hg : HoonMap.get g.blocks k with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      have ht' : t ∈ finTargets b0.fin := by
        have e : finTargets (renBlob (unproxy g.cond) b0).fin = finTargets b0.fin := finTargets_renFin _ _
        rw [e] at ht; exact ht
      exact ⟨fun e => htgt0 k b0 hg (by rw [← e]; exact ht'), fun e => hback k b0 hg (by rw [← e]; exact ht')⟩
  have hsame : ∀ k, (k ≠ 0 ∧ k ≠ o) → HoonMap.get R1 k = HoonMap.get (unpM g) k := by
    intro k hk
    rw [hR1, get_unpM, HoonMap.get_put, ite_eq_right hk.1, HoonMap.get_del, ite_eq_right hk.2]
  have h0 : HoonMap.get R1 0 = some (renBlob (unproxy g.cond) start) := by
    rw [hR1, HoonMap.get_put, ite_eq_left rfl]; rfl
  have ho : HoonMap.get (unpM g) o = some (renBlob (unproxy g.cond) start) := by
    rw [get_unpM, hs]; rfl
  refine runFrom_step_rel (R := Same) (J := fun j => j.there ≠ 0 ∧ j.there ≠ o) (j := jmp0 o) (j' := jmp0 0)
    ho h0 ?_ ?_
  · refine ORel.mono (fun _ _ h => h) (fun j hj => ?_)
      (blockStep_same O scry (renBlob (unproxy g.cond) start) [] st tr (jmp0 o) (Same.refl m))
    exact hC o _ ho j.there (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
  · intro st1 a a' tr1 j1 hA hj
    exact runFrom_same_on O (unpM g) R1 [] scry (fun k => k ≠ 0 ∧ k ≠ o) hsame
      (fun k b _ hb t ht => hC k b hb t ht) st1 a a' tr1 j1 hj hA

/-! ## 4. (STRAIGHT) -/

/-- **(STRAIGHT)**, for any blocks: the straight that `+to-straight` returns runs, on the split of the subject, as
the open code runs from `o` on the fill of the need. -/
theorem straight_law_of {g : Gen TM} {ned : Need} {o : Nat} {str : Straight TM}
    (h : toStraightF g.cond g.blocks ned o = some str) (hnd : (flattenNeed ned).Nodup)
    (hnp : ∀ r ∈ flattenNeed ned, HoonMap.get g.cond r = none)
    (htgt0 : ∀ k b, HoonMap.get g.blocks k = some b → 0 ∉ finTargets b.fin)
    (hback : ∀ k b, HoonMap.get g.blocks k = some b → o ∉ finTargets b.fin) :
    StraightLaw g ned o str := by
  obtain ⟨start, ρ, hs, hi, hmap, hneed, hch⟩ := toStraightF_spec h hnd hnp
  refine ⟨hneed, ?_⟩
  intro σ O st trace scry subj vals m hsp hfill
  have hrel : RenRel ρ m (SkaModel.regsOf vals) := entry_ren hi hmap hsp hfill
  have hRG : ∀ k, HoonMap.get (mapVals (renBlob (ρ ∘ unproxy g.cond)) (HoonMap.put (HoonMap.del g.blocks o) 0 start)) k
      = (HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map (renBlob (ρ ∘ unproxy g.cond)) :=
    fun k => get_mapVals _ _ _
  have hR1 : ∀ k, HoonMap.get (mapVals (renBlob (unproxy g.cond)) (HoonMap.put (HoonMap.del g.blocks o) 0 start)) k
      = (HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map (renBlob (unproxy g.cond)) :=
    fun k => get_mapVals _ _ _
  have hb0 : HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) 0 = some start := by
    rw [HoonMap.get_put, ite_eq_left rfl]
  have hbl : ∀ k, HoonMap.get (mapVals (renBlob (ρ ∘ unproxy g.cond)) (HoonMap.put (HoonMap.del g.blocks o) 0 start)) k
      = (HoonMap.get (mapVals (renBlob (unproxy g.cond)) (HoonMap.put (HoonMap.del g.blocks o) 0 start)) k).map
        (renBlob ρ) := by
    intro k
    rw [hRG, hR1]
    cases HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k with
    | none => rfl
    | some b =>
      show some _ = some _
      rw [renBlob_comp]
  rw [execEntry_runFrom,
    ← chase_entry O scry hRG hch hb0 (Or.inl rfl) st (SkaModel.regsOf vals) trace (jmp0 0) rfl,
    move_entry O scry hs hR1 htgt0 hback st m trace]
  exact (runFrom_ren hi O _ _ scry hbl st m (SkaModel.regsOf vals) trace (jmp0 0) hrel).symm

/-! ## 5. At the states of a compile -/

/-- The need that `+bake-need` leaves holds the registers of the need it was given, in their order. -/
theorem bake_sublist : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (res : Need × List (Nat × Noun)),
    bakeGo ned k imm = some res → (flattenNeed res.1).Sublist (flattenNeed ned)
  | Need.none, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · exact List.nil_sublist _
    · cases hr; exact List.nil_sublist _
  | Need.this r, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · exact List.nil_sublist _
    · cases hr; exact List.Sublist.refl _
  | Need.lax _ _ _ _, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · exact List.nil_sublist _
    · exact hr.elim
  | Need.pair p q, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · exact List.nil_sublist _
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      show (flattenNeed (consNeed l.1 rr.1)).Sublist (flattenNeed p ++ flattenNeed q)
      rw [flatten_consNeed]
      exact List.Sublist.append (bake_sublist p _ _ _ hp) (bake_sublist q _ _ _ hq)
  | Need.both r hh t, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · exact List.nil_sublist _
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      show (flattenNeed (if l.1 = Need.none ∧ rr.1 = Need.none then Need.this r else Need.both r l.1 rr.1)).Sublist
        (r :: (flattenNeed hh ++ flattenNeed t))
      by_cases hcn : l.1 = Need.none ∧ rr.1 = Need.none
      · rw [ite_eq_left hcn]
        exact List.Sublist.cons_cons r (List.nil_sublist _)
      · rw [ite_eq_right hcn]
        exact List.Sublist.cons_cons r (List.Sublist.append (bake_sublist hh _ _ _ hp) (bake_sublist t _ _ _ hq))

/-- What the loads of the baked registers change in the blocks: the body of the block `o`. -/
theorem addOps_shape {g3 g4 : Gen TM} {o : Nat} {ops : List Pole} (hd : g3.drop = false)
    (hadd : addOps o ops g3 = some ((), g4)) :
    g4.cond = g3.cond ∧ ∀ k b, HoonMap.get g4.blocks k = some b →
      ∃ b', HoonMap.get g3.blocks k = some b' ∧ b.fin = b'.fin := by
  unfold addOps at hadd
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)] at hadd
  cases hb : HoonMap.get g3.blocks o with
  | none => rw [hb] at hadd; cases hadd
  | some b3 =>
    rw [hb] at hadd
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at hadd
    subst hadd
    refine ⟨rfl, fun k b hk => ?_⟩
    have hk' : HoonMap.get (HoonMap.put g3.blocks o ({ b3 with body := ops ++ b3.body } : Blob)) k = some b := hk
    rw [HoonMap.get_put] at hk'
    by_cases e : k = o
    · rw [ite_eq_left e] at hk'
      cases hk'
      exact ⟨b3, by rw [e]; exact hb, rfl⟩
    · rw [ite_eq_right e] at hk'
      exact ⟨b, hk', rfl⟩

/-- **(STRAIGHT) at the states of a compile** with no pessimized shape, from what `+soft-done` leaves. -/
theorem straight_law {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.doneLeaves) :
    StraightLaw S.g4 S.bak.1 S.nex.th.there str := by
  obtain ⟨_, _, hnd, _, _⟩ := S.alloc
  obtain ⟨hcond, hblk⟩ := addOps_shape L.drop S.imm
  have hsub : (flattenNeed S.bak.1).Sublist (flattenNeed S.nedF) := bake_sublist _ _ _ _ S.bake
  refine straight_law_of S.fin (List.Nodup.sublist hsub hnd) (fun r hr => ?_) (fun k b hb => ?_) (fun k b hb => ?_)
  · rw [hcond]
    exact L.noProxy r (hsub.subset hr)
  · obtain ⟨b', hb', e⟩ := hblk k b hb
    rw [e]
    exact L.tgt0 k b' hb'
  · obtain ⟨b', hb', e⟩ := hblk k b hb
    rw [e]
    exact L.noBack k b' hb'

end Formalization.SkaModel.RunSpec
