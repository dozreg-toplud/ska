import lemmas.Ska.OptTrimSim

/-!
# The bracket of the trace hints of soft hinted code (track SH1, 2026-12-09; README Gaps SH1)

The leaf `br` of `SoftOptLeaves` (`Glue/SoftContractOpt.lean`) is `∃ K, Opt.TrimBr s.blocks K`, which
`+optimize`'s preservation of the code reads at every `+trim-trace-hints` (`trimKeepsBr`,
`Ska/OptTrimSim.lean`).  It is FALSE at 12 registered straights (`checks/Ska/RawInvRegCheck.lean`
FINDING 1), all in `softHinted`'s scope, none in `softContract`'s or `softPess`'s (each has a
`Nomm.mean`, so `noHint` is false).  Executed (`tools/hoon/softhintbr.py`, all 1,076):

* **Where.**  At all 12 the stack fails at the JOIN of `+soft-emit`'s deferred `%mean` (the block
  `[rum]` that both sides of the flag `f` of the tries reach): the plain side (`f = 0`) brings the
  frame of `%hmp a v` (key `%defer`), the fail side (`f ≠ 0`) that of `%hdp %mean rub` (key
  `%clue %mean rub`).  The epilogue is `brz f` to `%hme a v` or to `%hde %mean rum`, `rum` the join's
  parameter that receives `rub`.
* **Path-sensitive, keys with registers** (`pathR`, the loobean facts of `softrunreach.py`): FALSE at 5
  (165, 550, 591, 867, 984): on the fail side the `%hde` pops the key of `rum` with the key of `rub`
  on top, so no stack PER PATH exists either (`brOp` compares registers).  At the other 7 the epilogue
  is never reached on the fail side (the hinted formula does not return).
* **Path-sensitive, keys with values** (`pathV`, a phi argument copies a value): holds on all 1,076.
* **Static, with the keys the trim walk KEEPS keyless** (`TrimBrE` at `keptW`, below): holds on all
  1,076; so does `TrimBrE` at the soft `%mean` keys (every `%defer` key, the `%clue %mean` keys of a
  jump argument or a parameter), and the raw walk keeps every such key on all 1,076.  The walk drops
  some op on 86 raw straights (the `%spot` keys of 165 and 557 among the 12), so `+trim-trace-hints`
  is NOT the identity there and a bracket is needed.

**The weaker bracket** (`TrimBrE E`): `TrimBr` with the hint ops of the keys of `E` read as frames
without key (`eraseOp`: a `%hdp`/`%hde` of `%hunk`).  `TrimBr` is its instance at `E = ∅`
(`trimBrE_false`), and it is monotone in `E` (`trimBrE_mono`, `trimBrE_of_trimBr`).  The frames it
leaves keyless are kept on both traces by the simulation's relation `TrR` (its case `keep` at `none`),
so the preservation of `+trim-trace-hints` holds under it as soon as `E`'s keys are kept: that is the
NAMED PREMISE **`TrimKeepsBrE`** (at `E = keptW`, the keys the pass keeps; `TrimKeepsBr` is its
consequence `trimKeepsBr_of_E`).  It is the simulation `trim_keeps` with a parameter `E` on `brOp`
(the files `Ska/OptTrim*`), not proved here.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt

variable {Map : Type → Type} [HoonMap Map]

/-- The hint ops of the keys of `E` as frames without key: a keyed push of a key of `E` is a `%hdp` of
`%hunk`, a keyed pop a `%hde` of `%hunk`; every other op unchanged. -/
def eraseOp (E : TKey → Bool) (op : Pole) : Pole :=
  match traceKey op with
  | some (true, k) => if E k then Pole.hdp Tag.hunk 0 (A 0) else op
  | some (false, k) => if E k then Pole.hde Tag.hunk 0 (A 0) else op
  | none => op

/-- **Trace hints bracketed up to `E`**: `TrimBr` with the hint ops of the keys of `E` read by
`eraseOp`.  `TrimBr` is the instance at `E = ∅` (`trimBrE_false`). -/
def TrimBrE (E : TKey → Bool) (bl : Map Blob) (K : Nat → List (Option TKey)) : Prop :=
  K 0 = [] ∧ ∀ o b, Reach bl o → HoonMap.get bl o = some b →
    ∃ g, brBody (K o) (b.body.map (eraseOp E)) = some g ∧ ∀ j ∈ getJmps b.fin, K j.there = g

theorem eraseOp_false (op : Pole) : eraseOp (fun _ => false) op = op := by
  unfold eraseOp
  split <;> first | rfl | simp

theorem trimBrE_false {bl : Map Blob} {K : Nat → List (Option TKey)} :
    TrimBrE (fun _ => false) bl K ↔ TrimBr bl K := by
  have h : ∀ l : List Pole, l.map (eraseOp fun _ => false) = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, eraseOp_false, ih]
  unfold TrimBrE TrimBr
  simp only [h]

/-- The frames of the keys of `E` made keyless, on a stack. -/
def eraseStk (E : TKey → Bool) (g : List (Option TKey)) : List (Option TKey) :=
  g.map fun e => e.bind fun k => if E k then none else some k

theorem traceKey_hunk_p : traceKey (Pole.hdp Tag.hunk 0 (A 0)) = none := by
  simp [traceKey, Tag.hunk, Tag.spot, Tag.mean]

theorem traceKey_hunk_e : traceKey (Pole.hde Tag.hunk 0 (A 0)) = none := by
  simp [traceKey, Tag.hunk, Tag.spot, Tag.mean]

theorem stopTag_hunk : stopTag Tag.hunk = true := by simp [stopTag]

theorem brOp_hunk_p (g : List (Option TKey)) : brOp g (Pole.hdp Tag.hunk 0 (A 0)) = some (none :: g) := by
  simp only [brOp, traceKey_hunk_p, stopTag_hunk, if_true]

theorem brOp_hunk_e (g : List (Option TKey)) :
    brOp (none :: g) (Pole.hde Tag.hunk 0 (A 0)) = some g := by
  simp only [brOp, traceKey_hunk_e, stopTag_hunk, if_true]

/-- A step of the bracket on an op without key, on the stack with the keys of `E'` made keyless. -/
theorem brOp_none_erase (E' : TKey → Bool) {op : Pole} (e : traceKey op = none) {g g1 : List (Option TKey)}
    (h : brOp g op = some g1) : brOp (eraseStk E' g) op = some (eraseStk E' g1) := by
  unfold brOp at h ⊢
  rw [e] at h ⊢
  cases op
  case hdp n p f =>
    simp only at h ⊢
    cases hs : stopTag n <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> cases h <;> rfl
  case hde n p f =>
    simp only at h ⊢
    cases hs : stopTag n
    · simp only [hs, Bool.false_eq_true, if_false] at h ⊢; cases h; rfl
    · simp only [hs, if_true] at h ⊢
      cases g with
      | nil => simp at h
      | cons x g0 =>
        cases x with
        | none => simp only [Option.some.injEq] at h; subst h; rfl
        | some k => simp at h
  all_goals (simp only at h ⊢; cases h; rfl)

/-- **`brOp` up to more keys**: a step of the bracket at `E` is a step at any `E' ⊇ E`, on the stack
with the keys of `E'` made keyless. -/
theorem brOp_erase {E E' : TKey → Bool} (hE : ∀ k, E k = true → E' k = true) {g g1 : List (Option TKey)}
    {op : Pole} (h : brOp g (eraseOp E op) = some g1) :
    brOp (eraseStk E' g) (eraseOp E' op) = some (eraseStk E' g1) := by
  unfold eraseOp at h ⊢
  cases e : traceKey op with
  | none =>
    simp only [e] at h ⊢
    exact brOp_none_erase E' e h
  | some p =>
    obtain ⟨b, k⟩ := p
    cases b with
    | true =>
      simp only [e] at h ⊢
      cases hk : E k
      · simp only [hk, Bool.false_eq_true, if_false, brOp, e, Option.some.injEq] at h
        subst h
        cases hk' : E' k
        · simp only [hk', Bool.false_eq_true, if_false, brOp, e, eraseStk, List.map_cons, Option.bind_some]
        · simp only [hk', if_true, brOp_hunk_p, eraseStk, List.map_cons, Option.bind_some]
      · simp only [hk, if_true, brOp_hunk_p, Option.some.injEq] at h
        subst h
        simp only [hE k hk, if_true, brOp_hunk_p]
        rfl
    | false =>
      simp only [e] at h ⊢
      cases hk : E k
      · simp only [hk, Bool.false_eq_true, if_false, brOp, e] at h
        cases g with
        | nil => simp at h
        | cons x g0 =>
          cases x with
          | none => simp at h
          | some k' =>
            simp only at h
            split at h
            · rename_i hkk
              subst hkk
              simp only [Option.some.injEq] at h
              subst h
              cases hk' : E' k'
              · simp [hk', brOp, e, eraseStk]
              · simp only [hk', if_true, eraseStk, List.map_cons, Option.bind_some]
                exact brOp_hunk_e _
            · cases h
      · simp only [hk, if_true] at h
        simp only [hE k hk, if_true]
        cases g with
        | nil => simp [brOp, traceKey_hunk_e, stopTag_hunk] at h
        | cons x g0 =>
          cases x with
          | none =>
            rw [brOp_hunk_e, Option.some.injEq] at h
            subst h
            exact brOp_hunk_e _
          | some k' => simp [brOp, traceKey_hunk_e, stopTag_hunk] at h

theorem brBody_erase {E E' : TKey → Bool} (hE : ∀ k, E k = true → E' k = true) :
    ∀ (l : List Pole) {g g1 : List (Option TKey)}, brBody g (l.map (eraseOp E)) = some g1 →
      brBody (eraseStk E' g) (l.map (eraseOp E')) = some (eraseStk E' g1)
  | [], g, g1, h => by
    simp only [List.map_nil, brBody, Option.some.injEq] at h ⊢
    rw [h]
  | op :: l, g, g1, h => by
    simp only [List.map_cons, brBody] at h ⊢
    obtain ⟨g2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
    rw [brOp_erase hE h2]
    exact brBody_erase hE l h3

/-- **`TrimBrE` is monotone in `E`**: the stacks with the keys of `E'` made keyless. -/
theorem trimBrE_mono {E E' : TKey → Bool} (hE : ∀ k, E k = true → E' k = true) {bl : Map Blob}
    {K : Nat → List (Option TKey)} (h : TrimBrE E bl K) : TrimBrE E' bl fun o => eraseStk E' (K o) := by
  refine ⟨by show eraseStk E' (K 0) = []; rw [h.1]; rfl, fun o b hr hb => ?_⟩
  obtain ⟨g, hg, hj⟩ := h.2 o b hr hb
  exact ⟨eraseStk E' g, brBody_erase hE _ hg, fun j hjm => by show eraseStk E' (K j.there) = _; rw [hj j hjm]⟩

/-- **`TrimBr` gives the bracket up to any `E`.** -/
theorem trimBrE_of_trimBr (E : TKey → Bool) {bl : Map Blob} {K : Nat → List (Option TKey)} (h : TrimBr bl K) :
    TrimBrE E bl fun o => eraseStk E (K o) :=
  trimBrE_mono (E := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) (trimBrE_false.mpr h)

section
variable [MapKeys Map]

/-- **The keys `+trim-trace-hints` keeps** on `bl` at `topo`, `rev`: unsafe after the walk, or opened by no
op (`trimDrop` false at every op of the key); every key where the walk does not return (the pass then
returns nothing). -/
def keptW (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) (k : TKey) : Bool :=
  match trimWalk bl rev topo HoonMap.empty fun _ => false with
  | some uns => uns k || !decide (k ∈ trimOpened bl)
  | none => true

/-- **NAMED PREMISE (track SH1): the preservation of `+trim-trace-hints` under the weaker bracket**, the
frames of the keys the pass keeps keyless.  It is `trim_keeps` (`Ska/OptTrimSim.lean`) with a parameter
`E` on `brOp`: the relation `TrR` already keeps a keyless frame on both traces (`TrR.keep` at `none`),
`CntLe` does not count it, and a hint op of a key of `E` is kept (`trimDrop` false), so `kept_pole`
applies to it with the keyless frame.  Not proved: `Ska/OptTrim*` is another line's. -/
def TrimKeepsBrE : Prop :=
  ∀ (c : Straight Map) topo bl' K, TopoOK c.blocks topo →
    TrimBrE (keptW c.blocks topo (revCfg c.blocks topo)) c.blocks K →
    trimTraceHints c.blocks topo (revCfg c.blocks topo) = some bl' → Keeps c (withBlocks c bl')

/-- The premise is a generalization of the theorem `trimKeepsBr`: its hypothesis is weaker. -/
theorem trimKeepsBr_of_E (h : TrimKeepsBrE (Map := Map)) : TrimKeepsBr (Map := Map) :=
  fun c topo bl' _ ht hb htr => h c topo bl' _ ht (trimBrE_of_trimBr _ hb) htr

/-- **The bracket a hinted soft form can owe `+optimize`** (the replacement of `SoftOptLeaves.br`, report
of track SH1 section 7): at every `topo` with `TopoOK`, a stack per block up to the keys
`+trim-trace-hints` keeps there.  Executed on the 1,076 registered raw straights (all hold, the 12 of
`RawInvRegCheck` FINDING 1 included) and at every call of the pass inside the model's `+optimize`
(`checks/Glue/SoftHintBrCheck.lean`). -/
def BrW (bl : Map Blob) : Prop :=
  ∀ topo, TopoOK bl topo → ∃ K, TrimBrE (keptW bl topo (revCfg bl topo)) bl K

theorem brW_of_trimBr {bl : Map Blob} (h : ∃ K, TrimBr bl K) : BrW bl :=
  fun _ _ => let ⟨_, hK⟩ := h; ⟨_, trimBrE_of_trimBr _ hK⟩

/-- `+trim-trace-hints` keeps the code at a `topo` with `TopoOK` under `BrW`, given the premise. -/
theorem trim_keeps_brW (hP : TrimKeepsBrE (Map := Map)) {c : Straight Map} {topo : List Nat} {bl' : Map Blob}
    (hb : BrW c.blocks) (ht : TopoOK c.blocks topo)
    (h : trimTraceHints c.blocks topo (revCfg c.blocks topo) = some bl') : Keeps c (withBlocks c bl') :=
  let ⟨_, hK⟩ := hb topo ht; hP c topo bl' _ ht hK h

end

#check @eraseOp
#check @TrimBrE
#check @trimBrE_false
#check @eraseStk
#check @brOp_none_erase
#check @brOp_erase
#check @brBody_erase
#check @trimBrE_mono
#check @trimBrE_of_trimBr
#check @keptW
#check @TrimKeepsBrE
#check @trimKeepsBr_of_E
#check @BrW
#check @brW_of_trimBr
#check @trim_keeps_brW
#print axioms trimBrE_false
#print axioms trimBrE_mono
#print axioms trimBrE_of_trimBr
#print axioms trimKeepsBr_of_E
#print axioms brW_of_trimBr
#print axioms trim_keeps_brW

end Glue
end SkaModel
end Formalization
