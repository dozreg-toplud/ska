import proofs.Sound.Optimizer.OptSwitchTree
import proofs.Sound.Optimizer.OptRets

/-!
# The clause of products in parts under `+switch-chains`

`+switch-chains` deletes the tests of a chain behind its head, puts the nodes of a search tree (`stree`: a body
that is empty or one `%imm`, an end `%lti` or `%eqq`), and rewrites the head: a tagged head keeps its body and
gets the end `%clq`, a plain head drops the `%imm` ops of the first constant from its body, gets the ops of the
root behind it and the root's end.  None of that touches a call or a `%rtl`, so `RetsWf R s` of the blocks before
and of the blocks so far gives it of the blocks after (`switchTag_retsWf`, `switchPlain_retsWf`), and so through
the walk (`switchWalk_retsWf`, `switchChains_retsWf`).

The simulation of a plain chain (`OptSwitchPlain.lean`) needs of the blocks so far that every `%rtl` stands right
behind a call or a `%rtl`; it takes that from `RetsWf` of the blocks so far, which the walk keeps by this file.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

omit [MapKeys Map] in
theorem RetsWf.put {R : Shapes} {s : Rets} {bl : Map Blob} (h : RetsWf R s bl) (k : Nat) {b : Blob}
    (hb : RtlBehind R b ∧ RetsFit R s b) : RetsWf R s (HoonMap.put bl k b) := by
  intro o b' hb'
  rw [HoonMap.get_put] at hb'
  split at hb'
  · cases hb'; exact hb
  · exact h o b' hb'

omit [MapKeys Map] in
theorem RetsWf.dels {R : Shapes} {s : Rets} {bl : Map Blob} (h : RetsWf R s bl) (ids : List Nat) :
    RetsWf R s (ids.foldl HoonMap.del bl) := by
  intro o b hb
  rw [get_foldl_del] at hb
  split at hb
  · cases hb
  · exact h o b hb

omit [MapKeys Map] in
/-- **The search tree**: its nodes are well-formed code, the body of its root is empty or one `%imm`, and the
end of the root fits every shape. -/
theorem stree_rets {R : Shapes} {s : Rets} (d mis : Nat) : ∀ (n : Nat) (cas : List SCase) (ids : List Nat)
    (out : Map Blob) (nb : List Pole) (nf : Termin) (ids' : List Nat) (out' : Map Blob),
    stree d mis n cas ids out = some (nb, nf, ids', out') → RetsWf R s out →
    RetsWf R s out' ∧ (∀ p ∈ nb, opCls p = OpCls.plain) ∧ retsFin R s nf = true
  | 0, cas, ids, out, nb, nf, ids', out', h, _ => by simp [stree] at h
  | n + 1, [], ids, out, nb, nf, ids', out', h, _ => by simp [stree] at h
  | n + 1, [x], ids, out, nb, nf, ids', out', h, hw => by
    simp only [stree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨hw, fun p hp => ?_, rfl⟩
    simp only [List.mem_singleton] at hp
    subst hp; rfl
  | n + 1, x :: y :: t, ids, out, nb, nf, ids', out', h, hw => by
    rw [stree.eq_def] at h
    simp only at h
    generalize x :: y :: t = all at h
    generalize (all.length / 2) = haf at h
    cases hd : List.drop haf all with
    | nil => rw [hd] at h; simp at h
    | cons h0 tl =>
    rw [hd] at h
    rcases ids with _ | ⟨lid, _ | ⟨rid, rest⟩⟩
    · simp at h
    · simp at h
    simp only at h
    cases hL : stree d mis n (all.take haf) rest out with
    | none => simp [hL] at h
    | some L =>
    obtain ⟨lb, lf, lids, lout⟩ := L
    simp only [hL, Option.bind_some] at h
    cases hR : stree d mis n (h0 :: tl) lids (HoonMap.put lout lid ⟨[], lb, lf⟩) with
    | none => simp [hR] at h
    | some R' =>
    obtain ⟨rb, rf, rids, rout⟩ := R'
    simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hwL, hbL, hfL⟩ := stree_rets d mis n _ _ _ _ _ _ _ hL hw
    obtain ⟨hwR, hbR, hfR⟩ := stree_rets d mis n _ _ _ _ _ _ _ hR
      (RetsWf.put hwL lid ⟨rtlGo_plain R lb 1 hbL, hfL⟩)
    exact ⟨RetsWf.put hwR rid ⟨rtlGo_plain R rb 1 hbR, hfR⟩, fun p hp => by simp at hp, rfl⟩

omit [MapKeys Map] in
/-- The body of the root of the search tree does not begin with a `%rtl`: it is empty or one `%imm`. -/
theorem stree_rtlHead (d mis : Nat) (n : Nat) (cas : List SCase) (ids : List Nat) (out : Map Blob)
    (nb : List Pole) (nf : Termin) (ids' : List Nat) (out' : Map Blob)
    (h : stree d mis n cas ids out = some (nb, nf, ids', out')) : rtlHead nb = false := by
  cases n with
  | zero => simp [stree] at h
  | succ n =>
  match cas, h with
  | [], h => simp [stree] at h
  | [x], h =>
    simp only [stree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | x :: y :: t, h =>
    rw [stree.eq_def] at h
    simp only at h
    generalize x :: y :: t = all at h
    generalize (all.length / 2) = haf at h
    cases hd : List.drop haf all with
    | nil => rw [hd] at h; simp at h
    | cons h0 tl =>
    rw [hd] at h
    rcases ids with _ | ⟨lid, _ | ⟨rid, rest⟩⟩
    · simp at h
    · simp at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rfl, -⟩ := h
    rfl

omit [MapKeys Map] in
/-- **A tagged chain keeps the clause.** -/
theorem switchTag_retsWf {R : Shapes} {s : Rets} {bl out out' : Map Blob} {fuel o : Nat} {cs : List STest}
    {done done' : List Nat} (h : switchTag bl out fuel o cs done = some (out', done'))
    (hb : RetsWf R s bl) (hw : RetsWf R s out) : RetsWf R s out' := by
  unfold switchTag at h
  cases cs with
  | nil => cases h
  | cons t0 tl =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨cas, -, ⟨nb, nf, ids2, nout⟩, hs, b, hbo, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨hwT, hbT, hfT⟩ := stree_rets (R := R) (s := s) _ _ _ _ _ _ _ _ _ _ hs (RetsWf.dels hw _)
    have hroot : RtlBehind R (⟨[], Pole.hed t0.s t0.d :: nb, nf⟩ : Blob) :=
      rtlGo_plain R _ 1 fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hbT p hp
    exact RetsWf.put (RetsWf.put hwT _ ⟨hroot, hfT⟩) _ ⟨(hb o b hbo).1, rfl⟩

omit [HoonMap Map] [MapKeys Map] in
/-- The `filter` of `switchPlain` drops `%imm` ops only. -/
theorem plainFilter_thin (r : Nat) (l : List Pole) :
    Thin l (l.filter fun op => match op with
      | Pole.imm _ dd => !(decide (dd = r))
      | _ => true) :=
  Thin.filter _ (fun q hq => by cases q <;> first | rfl | simp at hq) l

omit [MapKeys Map] in
/-- **A plain chain keeps the clause.** -/
theorem switchPlain_retsWf {R : Shapes} {s : Rets} {bl out out' : Map Blob} {fuel o nex nex' : Nat}
    {ps : List (Nat × SPlain)} {done done' : List Nat}
    (h : switchPlain bl out fuel o ps done nex = some (out', done', nex'))
    (hb : RetsWf R s bl) (hw : RetsWf R s out) : RetsWf R s out' := by
  unfold switchPlain at h
  cases ps with
  | nil => cases h
  | cons p0 pl =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨cas, -, h⟩ := h
    generalize freshIds (2 * cas.length - 2 + 1) ((pl.map Prod.fst).take (2 * cas.length - 2))
      (2 * cas.length - 2) nex = fr at h
    obtain ⟨ids, nex2⟩ := fr
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨nb, nf, ids2, nout⟩, hs, b, hbo, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    obtain ⟨hwT, hbT, hfT⟩ := stree_rets (R := R) (s := s) _ _ _ _ _ _ _ _ _ _ hs (RetsWf.dels hw _)
    refine RetsWf.put hwT _ (b := ⟨b.par, _ ++ nb, nf⟩) ⟨?_, hfT⟩
    exact rtlGo_append R _ 1 0 nb (rtlGo_thin R (plainFilter_thin p0.2.r b.body) 1 0 (hb o b hbo).1)
      (rtlGo_plain R nb 1 hbT)

/-- **The walk of `+switch-chains` keeps the clause.** -/
theorem switchWalk_retsWf {R : Shapes} {s : Rets} {bl : Map Blob} (rev : Map (List Nat)) (fuel : Nat)
    (hb : RetsWf R s bl) : ∀ (topo : List Nat) (out : Map Blob) (done : List Nat) (nex : Nat) (out' : Map Blob),
    switchWalk bl rev fuel topo out done nex = some out' → RetsWf R s out → RetsWf R s out'
  | [], out, done, nex, out', h, hw => by
    simp only [switchWalk, Option.some.injEq] at h
    subst h; exact hw
  | o :: rest, out, done, nex, out', h, hw => by
    simp only [switchWalk] at h
    split at h
    · exact switchWalk_retsWf rev fuel hb rest out done nex out' h hw
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨cs, -, h⟩ := h
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨out1, done1⟩, h1, h⟩ := h
        exact switchWalk_retsWf rev fuel hb rest out1 done1 nex out' h (switchTag_retsWf h1 hb hw)
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨ps, -, h⟩ := h
        split at h
        · exact switchWalk_retsWf rev fuel hb rest out done nex out' h hw
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨out1, done1, nex1⟩, h1, h⟩ := h
          exact switchWalk_retsWf rev fuel hb rest out1 done1 nex1 out' h (switchPlain_retsWf h1 hb hw)

/-- **`+switch-chains` keeps the clause of products in parts.** -/
theorem switchChains_retsWf {R : Shapes} {s : Rets} {fuel : Nat} {bl bl' : Map Blob}
    (h : switchChains fuel bl = some bl') (hw : RetsWf R s bl) : RetsWf R s bl' := by
  simp only [switchChains, Option.bind_eq_some_iff] at h
  obtain ⟨topo, -, h⟩ := h
  exact switchWalk_retsWf _ fuel hw topo bl [] _ bl' h hw

end Opt
end SkaModel
end Formalization
