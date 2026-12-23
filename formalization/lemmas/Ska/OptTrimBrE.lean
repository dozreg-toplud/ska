import lemmas.Ska.OptTrimBr
import lemmas.Ska.OptTrimSim

/-!
# (BR): the passes of `+optimize-once` keep the bracket up to a set of keys (track OPT, run three)

`lemmas/Ska/OptTrimBr.lean` carries the plain bracket `TrimBr` through `+remove-useless-branching`, `+remove-hops`,
`+remove-empty-middle`, `+remove-dead-code` and `+trim-trace-hints`.  This file carries `TrimBrE E` (the hint ops of
the keys of `E` read as frames without key, `lemmas/Ska/OptTrim.lean`) through the same five passes, for every `E`:
the four structural passes put and drop only ops without a trace key, which `eraseOp E` leaves as they are; the
trim pass needs that it keeps the keys of `E` (`trim_trimBrE`, the hypothesis `trim_keepsE` has too).

The proofs are those of the plain file with `b.body.map (eraseOp E)` in the place of `b.body`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] {E : TKey → Bool}

/-! ## The general form -/

/-- Ops without a trace key are not erased. -/
theorem erase_free : ∀ (l : List Pole), (∀ op ∈ l, traceKey op = none) → l.map (eraseOp E) = l
  | [], _ => rfl
  | op :: l, h => by
    rw [List.map_cons, eraseOp_none (h op List.mem_cons_self),
      erase_free l fun o ho => h o (List.mem_cons_of_mem _ ho)]

theorem trimBrE_of' {bl bl' : Map Blob} {K' : Nat → List (Option TKey)} (hK0 : K' 0 = [])
    (hb : ∀ o b', Reach bl o → HoonMap.get bl' o = some b' →
      ∃ g, brBody (K' o) (b'.body.map (eraseOp E)) = some g ∧
        ∀ j ∈ getJmps b'.fin, K' j.there = g ∧ Reach bl j.there) :
    TrimBrE E bl' K' := by
  have hsub : ∀ o, Reach bl' o → Reach bl o := by
    intro o h
    induction h with
    | zero => exact Reach.zero
    | jump _ hb' hj ih =>
      obtain ⟨g, -, h⟩ := hb _ _ ih hb'
      exact (h _ hj).2
  refine ⟨hK0, fun o b' ho hb' => ?_⟩
  obtain ⟨g, h1, h2⟩ := hb o b' (hsub o ho) hb'
  exact ⟨g, h1, fun j hj => (h2 j hj).1⟩

/-! ## `+remove-useless-branching` -/

section
variable [MapKeys Map]

theorem rub_trimBrE {bl bl' : Map Blob} {ch : Bool} {K : Nat → List (Option TKey)}
    (h : removeUselessBranching bl = some (ch, bl')) (hb : TrimBrE E bl K) : TrimBrE E bl' K := by
  have H := rub_blocks h
  refine trimBrE_of' (bl := bl) hb.1 fun o b' ho hb' => ?_
  obtain ⟨b, e, hb0, he, rfl⟩ := H.back hb'
  obtain ⟨g, hg, hK⟩ := hb.2 o b ho hb0
  simp only [rubBlob]
  rcases rubFin_cases he with rfl | ⟨z, o', nz, -, -, -, -, h2, hf⟩
  · exact ⟨g, by simpa using hg, fun j hj => ⟨hK j hj, Reach.jump ho hb0 hj⟩⟩
  · have hz : z ∈ getJmps b.fin := by
      rcases hf with ⟨s, hf, -⟩ | ⟨s, hf, -⟩ | ⟨l, r, hf, -⟩ | ⟨s, hf, -⟩ <;> simp [hf, getJmps]
    have he1 : ∀ op ∈ e.1, traceKey op = none := by
      rcases hf with ⟨s, -, h1⟩ | ⟨s, -, h1⟩ | ⟨l, r, -, h1⟩ | ⟨s, -, h1⟩ <;> rw [h1] <;> simp [traceKey]
    have he2 : ∀ op ∈ e.1, NoFrame op := by
      rcases hf with ⟨s, -, h1⟩ | ⟨s, -, h1⟩ | ⟨l, r, -, h1⟩ | ⟨s, -, h1⟩ <;> rw [h1] <;>
        simp [NoFrame, brOp, traceKey]
    refine ⟨g, by rw [List.map_append, brBody_append, hg, Option.bind_some, erase_free _ he1];
                  exact brBody_noFrame _ _ he2, fun j hj => ?_⟩
    rw [h2] at hj
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨hK z hz, Reach.jump (j := z) ho hb0 hz⟩

end

/-! ## `+remove-hops` -/

theorem hopSeg_tfree : ∀ (as : List (Option Nat)) (ps : List Nat) (acc ops : List Pole),
    (∀ op ∈ acc, traceKey op = none) → hopSeg as ps acc = some ops → ∀ op ∈ ops, traceKey op = none
  | [], [], acc, ops, h, e => by simp only [hopSeg, Option.some.injEq] at e; subst e; exact h
  | [], _ :: _, _, _, _, e => by simp [hopSeg] at e
  | _ :: _, [], _, _, _, e => by simp [hopSeg] at e
  | a :: as, p :: ps, acc, ops, h, e => by
    simp only [hopSeg] at e
    refine hopSeg_tfree as ps _ ops (fun op hop => ?_) e
    rcases List.mem_cons.mp hop with rfl | hop
    · cases a <;> simp [traceKey]
    · exact h op hop

/-- Along a merged chain the stacks agree. -/
theorem mtail_brE {bl : Map Blob} {rev : Map (List Nat)} {K : Nat → List (Option TKey)} (hb : TrimBrE E bl K)
    {o : Nat} {b : Blob} {T : List Pole} {F : Termin} (h : MTail bl rev o b T F) :
    Reach bl o → HoonMap.get bl o = some b →
      ∃ g, brBody (K o) ((b.body ++ T).map (eraseOp E)) = some g ∧
        ∀ j ∈ getJmps F, K j.there = g ∧ Reach bl j.there := by
  induction h with
  | @stop o b _ =>
    intro ho hb0
    obtain ⟨g, hg, hK⟩ := hb.2 o b ho hb0
    exact ⟨g, by simpa using hg, fun j hj => ⟨hK j hj, Reach.jump ho hb0 hj⟩⟩
  | @link o b t b1 ops T F hf _ hb1 hs _ ih =>
    intro ho hb0
    obtain ⟨g0, hg0, hK0⟩ := hb.2 o b ho hb0
    have ht : t ∈ getJmps b.fin := by simp [hf, getJmps]
    obtain ⟨g, hg, hK⟩ := ih (Reach.jump ho hb0 ht) hb1
    refine ⟨g, ?_, hK⟩
    have hops := hopSeg_tfree _ _ [] ops (fun _ h => absurd h List.not_mem_nil) hs
    rw [List.append_assoc ops b1.body T, List.map_append, List.map_append, erase_free ops hops,
      brBody_append (K o), hg0, Option.bind_some, brBody_append g0 ops,
      brBody_noFrame ops g0 (hopSeg_noFrame _ _ [] ops (fun _ h => absurd h List.not_mem_nil) hs),
      Option.bind_some]
    rw [← hK0 t ht]
    exact hg

theorem hops_trimBrE {fuel : Nat} {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat} {ch : Bool}
    {bl' : Map Blob} {K : Nat → List (Option TKey)} (hn : topo.Nodup) (h0 : topo.head? = some 0)
    (h : removeHops fuel bl rev topo = some (ch, bl')) (hb : TrimBrE E bl K) : TrimBrE E bl' K := by
  have H := hops_blocks hn h0 h
  refine trimBrE_of' (bl := bl) hb.1 fun o b' ho hb' => ?_
  obtain ⟨b, T, F, hb0, hmt, rfl⟩ := H.back o b' hb'
  exact mtail_brE hb hmt ho hb0

/-! ## `+remove-empty-middle` -/

/-- What the lemmas on the rewritten jumps use of a bracket: an empty block passes its stack on. -/
def EmptyPass (bl : Map Blob) (K : Nat → List (Option TKey)) : Prop :=
  ∀ o b, Reach bl o → HoonMap.get bl o = some b → b.body = [] → ∀ j ∈ getJmps b.fin, K j.there = K o

theorem emptyPass_of {bl : Map Blob} {K : Nat → List (Option TKey)} (hb : TrimBrE E bl K) : EmptyPass bl K := by
  intro o b ho hb0 hbody j hj
  obtain ⟨g, hg, hK⟩ := hb.2 o b ho hb0
  rw [hbody] at hg
  simp only [List.map_nil, brBody, Option.some.injEq] at hg
  rw [hK j hj, hg]

theorem rewriteJump_brE {bl : Map Blob} {K : Nat → List (Option TKey)} (hb : EmptyPass bl K) :
    ∀ (n : Nat) (j j' : Jmp), rewriteJump bl n j = some j' → Reach bl j.there →
      K j'.there = K j.there ∧ Reach bl j'.there
  | 0, _, _, h, _ => by simp [rewriteJump] at h
  | n + 1, j, j', h, hr => by
    simp only [rewriteJump] at h
    split at h
    · cases h; exact ⟨rfl, hr⟩
    · obtain ⟨nex, hnex, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
      · split at h
        · cases h; exact ⟨rfl, hr⟩
        · rename_i hbody
          have hbody' : nex.body = [] := by simpa using hbody
          split at h
          · rename_i t hfin
            split at h
            · cases h; exact ⟨rfl, hr⟩
            · have ht : t ∈ getJmps nex.fin := by simp [hfin, getJmps]
              obtain ⟨e1, e2⟩ := rewriteJump_brE hb n t j' h (Reach.jump hr hnex ht)
              exact ⟨e1.trans (hb _ nex hr hnex hbody' t ht), e2⟩
          · cases h; exact ⟨rfl, hr⟩

theorem rewriteHop_brE {bl : Map Blob} {rd : Nat → List Nat} {K : Nat → List (Option TKey)} (hb : EmptyPass bl K) :
    ∀ (n : Nat) (j j' : Jmp), rewriteHop bl rd n j = some j' → Reach bl j.there →
      K j'.there = K j.there ∧ Reach bl j'.there
  | 0, _, _, h, _ => by simp [rewriteHop] at h
  | n + 1, j, j', h, hr => by
    simp only [rewriteHop] at h
    obtain ⟨nex, hnex, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; exact ⟨rfl, hr⟩
    · rename_i hbody
      have hbody' : nex.body = [] := by simpa using hbody
      split at h
      · rename_i t hfin
        split at h
        · cases h; exact ⟨rfl, hr⟩
        · obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.mp h
          have ht : t ∈ getJmps nex.fin := by simp [hfin, getJmps]
          obtain ⟨e1, e2⟩ := rewriteHop_brE hb n ⟨t.args.map (passArg s), t.there⟩ j' h
            (show Reach bl t.there from Reach.jump hr hnex ht)
          exact ⟨e1.trans (hb _ nex hr hnex hbody' t ht), e2⟩
      · cases h; exact ⟨rfl, hr⟩

theorem middleFin_brE {bl : Map Blob} {rd : Nat → List Nat} {fuel : Nat} {K : Nat → List (Option TKey)}
    (hb : EmptyPass bl K) {f f' : Termin} (h : middleFin bl rd fuel f = some f')
    (hr : ∀ j ∈ getJmps f, Reach bl j.there) :
    ∀ j' ∈ getJmps f', ∃ j ∈ getJmps f, K j'.there = K j.there ∧ Reach bl j'.there := by
  have two : ∀ (z o z' o' : Jmp), rewriteJump bl fuel z = some z' → rewriteJump bl fuel o = some o' →
      Reach bl z.there → Reach bl o.there → ∀ j' ∈ [z', o'], ∃ j ∈ [z, o], K j'.there = K j.there ∧ Reach bl j'.there := by
    intro z o z' o' hz ho rz ro j' hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · exact ⟨z, by simp, rewriteJump_brE hb fuel z _ hz rz⟩
    · exact ⟨o, by simp, rewriteJump_brE hb fuel o _ ho ro⟩
  cases f with
  | clq s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact two z o z' o' hz ho (hr z (by simp [getJmps])) (hr o (by simp [getJmps]))
  | eqq l r z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact two z o z' o' hz ho (hr z (by simp [getJmps])) (hr o (by simp [getJmps]))
  | brn s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact two z o z' o' hz ho (hr z (by simp [getJmps])) (hr o (by simp [getJmps]))
  | brz s z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    exact two z o z' o' hz ho (hr z (by simp [getJmps])) (hr o (by simp [getJmps]))
  | hop t =>
    simp only [middleFin, Option.map_eq_some_iff] at h
    obtain ⟨t', ht', rfl⟩ := h
    intro j' hj'
    simp only [getJmps, List.mem_singleton] at hj'
    subst hj'
    exact ⟨t, by simp [getJmps], rewriteHop_brE hb fuel t _ ht' (hr t (by simp [getJmps]))⟩
  | lti n s z o =>
    simp only [middleFin, Option.some.injEq] at h
    subst h
    exact fun j' hj' => ⟨j', hj', rfl, hr j' hj'⟩
  | jmp => simp only [middleFin, Option.some.injEq] at h; subst h; simp [getJmps]
  | jmf => simp only [middleFin, Option.some.injEq] at h; subst h; simp [getJmps]
  | jsp => simp only [middleFin, Option.some.injEq] at h; subst h; simp [getJmps]
  | jsf => simp only [middleFin, Option.some.injEq] at h; subst h; simp [getJmps]
  | don => simp only [middleFin, Option.some.injEq] at h; subst h; simp [getJmps]
  | bom => simp only [middleFin, Option.some.injEq] at h; subst h; simp [getJmps]

section
variable [MapKeys Map]

theorem mid_trimBrE {fuel : Nat} {bl bl' : Map Blob} {ch : Bool} {K : Nat → List (Option TKey)}
    (h : removeEmptyMiddle fuel bl = some (ch, bl')) (hb : TrimBrE E bl K) : TrimBrE E bl' K := by
  have H := mid_blocks h
  refine trimBrE_of' (bl := bl) hb.1 fun o b' ho hb' => ?_
  obtain ⟨b, f', hb0, hf', rfl⟩ := H.back hb'
  obtain ⟨g, hg, hK⟩ := hb.2 o b ho hb0
  refine ⟨g, hg, fun j' hj' => ?_⟩
  obtain ⟨j, hj, e1, e2⟩ := middleFin_brE (emptyPass_of hb) hf' (fun j hj => Reach.jump ho hb0 hj) j' hj'
  exact ⟨e1.trans (hK j hj), e2⟩

end

/-! ## `+remove-dead-code` -/

theorem deadF_brE : ∀ (l : List Pole) (S : List Nat) (g : List (Option TKey)),
    brBody g ((deadF l S).1.map (eraseOp E)) = brBody g (l.map (eraseOp E))
  | [], _, _ => rfl
  | p :: rest, S, g => by
    rcases deadF_cons p rest S with h | ⟨d, hd, -, h⟩
    · rw [h]
      simp only [List.map_cons, brBody]
      cases brOp g (eraseOp E p) with
      | none => rfl
      | some g' => exact deadF_brE rest S g'
    · have hp : traceKey p = none := by cases p <;> simp_all [safeAssign, traceKey]
      rw [h, deadF_brE rest S g]
      simp only [List.map_cons, brBody, eraseOp_none hp, noFrame_safe hd g, Option.bind_some]

theorem dead_trimBrE {bl bl' : Map Blob} {topo : List Nat} {K : Nat → List (Option TKey)} (ht : TopoOK bl topo)
    (h : removeDeadCode bl topo.reverse = some bl') (hb : TrimBrE E bl K) : TrimBrE E bl' K := by
  obtain ⟨Sf, DW⟩ := dead_walk ht h
  refine trimBrE_of' (bl := bl) hb.1 fun o b' ho hb' => ?_
  obtain ⟨b, hb0, hb1, -⟩ := DW.blk o (ht.2.2.2.1 o ho)
  rw [hb1] at hb'; cases hb'
  obtain ⟨g, hg, hK⟩ := hb.2 o b ho hb0
  exact ⟨g, by rw [deadF_brE]; exact hg, fun j hj => ⟨hK j hj, Reach.jump ho hb0 hj⟩⟩

/-! ## `+trim-trace-hints` -/

/-- The pass keeps an erased op as it keeps the op, when it drops no key of `E`. -/
theorem tkeep_erase {uns : Uns} {opened : List TKey} (hE : ∀ k, E k = true → ¬ TDrop uns opened k) (op : Pole) :
    tkeep uns opened (eraseOp E op) = tkeep uns opened op := by
  cases e : traceKey op with
  | none => rw [eraseOp_none e]
  | some p =>
    obtain ⟨b, k⟩ := p
    cases hk : E k with
    | false => rw [eraseOp_out e hk]
    | true =>
      have hkf : kf uns opened (some k) = true := by
        cases hu : uns k with
        | true => simp [kf, hu]
        | false =>
          have hno : k ∉ opened := fun hm => hE k hk ⟨hu, hm⟩
          simp [kf, hu, hno]
      rw [tkeep_of e, hkf]
      cases b with
      | true => rw [eraseOp_push e hk]; simp [tkeep, trimDrop, traceKey_hunkP]
      | false => rw [eraseOp_pop e hk]; simp [tkeep, trimDrop, traceKey_hunkE]

theorem filter_erase {uns : Uns} {opened : List TKey} (hE : ∀ k, E k = true → ¬ TDrop uns opened k) :
    ∀ l : List Pole, (l.filter (tkeep uns opened)).map (eraseOp E) = (l.map (eraseOp E)).filter (tkeep uns opened)
  | [] => rfl
  | op :: l => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, tkeep_erase hE op]
    cases tkeep uns opened op with
    | true => simp only [if_true, List.map_cons]; rw [filter_erase hE l]
    | false => simp only [Bool.false_eq_true, if_false]; exact filter_erase hE l

section
variable [MapKeys Map]

/-- **`+trim-trace-hints` keeps `TrimBrE E`** when it drops no key of `E`, with the frames of dropped keys
filtered out of every stack. -/
theorem trim_trimBrE {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    {K : Nat → List (Option TKey)} (h : trimTraceHints bl topo rev = some bl') (hb : TrimBrE E bl K)
    (hE : ∀ uf, trimWalk bl rev topo HoonMap.empty (fun _ => false) = some uf →
      ∀ k, E k = true → uf k = true ∨ k ∉ trimOpened bl) :
    ∃ K', TrimBrE E bl' K' := by
  unfold trimTraceHints at h
  obtain ⟨uns, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  have hE' : ∀ k, E k = true → ¬ TDrop uns (trimOpened bl) k := by
    intro k hk hd
    rcases hE uns hu k hk with h1 | h1
    · rw [hd.1] at h1; cases h1
    · exact h1 hd.2
  refine ⟨fun o => (K o).filter (kf uns (trimOpened bl)),
    trimBrE_of' (bl := bl) (by rw [hb.1]; rfl) fun o b' ho hb' => ?_⟩
  rw [trimRun_get] at hb'
  obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb'
  obtain ⟨g, hg, hK⟩ := hb.2 o b ho hb0
  refine ⟨g.filter (kf uns (trimOpened bl)), ?_, fun j hj => ⟨by rw [hK j hj], Reach.jump ho hb0 hj⟩⟩
  show brBody _ ((b.body.filter (tkeep uns (trimOpened bl))).map (eraseOp E)) = _
  rw [filter_erase hE']
  exact trim_br_body uns _ _ (K o) g hg

end

end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.rub_trimBrE
#print axioms Formalization.SkaModel.Opt.hops_trimBrE
#print axioms Formalization.SkaModel.Opt.mid_trimBrE
#print axioms Formalization.SkaModel.Opt.dead_trimBrE
#print axioms Formalization.SkaModel.Opt.trim_trimBrE
