import proofs.Sound.Optimizer.Opt
import proofs.Sound.Interpreter.Parts

/-!
# The clause of products in parts under the passes: the general laws

`RetsWf R s bl` (`proofs/Model/Ska/RtlBehind.lean`): in every block the `%rtl` ops stand right behind their calls,
as many as the callee's shape says and with the indices in order (`RtlBehind`, the walk `rtlGo`), and the end of
the block fits the shape `s` of the function (`RetsFit`, `retsFin`).

The walk reads of an op only its class (`opCls`): the callee of a `%cal` or `%caf`, the index of a `%rtl`, nothing
of any other op.  So the clause is kept by what the passes of `+optimize` do to a body:

* two bodies in one list (`rtlGo_append`: `+remove-hops`, and the epilogue of `+remove-useless-branching`);
* ops that are no call and no `%rtl` dropped, the others replaced by ops of the same class (`Thin`,
  `rtlGo_thin`: `+trim-trace-hints`, `+remove-dead-code`, `+alias`).
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- What the walk `rtlGo` reads of an op. -/
inductive OpCls where
  | call (a : Bell)
  | rtl (i : Nat)
  | plain

/-- The class of an op: the callee of a `%cal` or `%caf`, the index of a `%rtl`. -/
def opCls : Pole → OpCls
  | Pole.cal a _ _ => OpCls.call a
  | Pole.caf a _ _ _ => OpCls.call a
  | Pole.rtl i _ => OpCls.rtl i
  | _ => OpCls.plain

/-- One op of the walk: the index and the count of the `%rtl` ops that must come next, `none` where the walk
stops. -/
def rtlNext (R : Shapes) (i : Nat) : Nat → OpCls → Option (Nat × Nat)
  | n + 1, OpCls.rtl j => if j = i then some (i + 1, n) else none
  | 0, OpCls.rtl _ => none
  | 0, OpCls.call a => some (1, (R a).size - 1)
  | _ + 1, OpCls.call _ => none
  | 0, OpCls.plain => some (i, 0)
  | _ + 1, OpCls.plain => none

theorem rtlGo_cons (R : Shapes) (i n : Nat) (p : Pole) (l : List Pole) :
    rtlGo R i n (p :: l) =
      match rtlNext R i n (opCls p) with
      | some x => rtlGo R x.1 x.2 l
      | none => false := by
  cases n <;> cases p <;> simp only [rtlGo, rtlNext, opCls]
  case succ.rtl n j d =>
    by_cases h : j = i
    · simp [h]
    · simp [h]

theorem rtlGo_nil (R : Shapes) (i n : Nat) : rtlGo R i n [] = decide (n = 0) := by
  cases n <;> simp [rtlGo]

/-- With no `%rtl` awaited the index does not matter. -/
theorem rtlGo_i (R : Shapes) : ∀ (l : List Pole) (i j : Nat), rtlGo R i 0 l = rtlGo R j 0 l
  | [], _, _ => by simp [rtlGo]
  | p :: l, i, j => by
    rw [rtlGo_cons, rtlGo_cons]
    cases opCls p with
    | call a => rfl
    | rtl k => rfl
    | plain => exact rtlGo_i R l i j

/-- **Two bodies in one list.** -/
theorem rtlGo_append (R : Shapes) : ∀ (K : List Pole) (i n : Nat) (L : List Pole),
    rtlGo R i n K = true → rtlGo R 1 0 L = true → rtlGo R i n (K ++ L) = true
  | [], i, n, L, hK, hL => by
    cases n with
    | zero => rw [List.nil_append, rtlGo_i R L i 1]; exact hL
    | succ n => simp [rtlGo] at hK
  | p :: K, i, n, L, hK, hL => by
    rw [List.cons_append, rtlGo_cons]
    rw [rtlGo_cons] at hK
    cases h : rtlNext R i n (opCls p) with
    | none => rw [h] at hK; cases hK
    | some x => rw [h] at hK; exact rtlGo_append R K x.1 x.2 L hK hL

/-- A body of ops that are no calls and no `%rtl`. -/
theorem rtlGo_plain (R : Shapes) : ∀ (l : List Pole) (i : Nat), (∀ p ∈ l, opCls p = OpCls.plain) →
    rtlGo R i 0 l = true
  | [], _, _ => by simp [rtlGo]
  | p :: l, i, h => by
    rw [rtlGo_cons, h p List.mem_cons_self]
    exact rtlGo_plain R l i fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **A body after a pass that drops and rewrites ops one by one**: an op that is kept has the class it had, and
a dropped op is no call and no `%rtl`. -/
inductive Thin : List Pole → List Pole → Prop
  | nil : Thin [] []
  | keep {p p' : Pole} {l l' : List Pole} : opCls p' = opCls p → Thin l l' → Thin (p :: l) (p' :: l')
  | drop {p : Pole} {l l' : List Pole} : opCls p = OpCls.plain → Thin l l' → Thin (p :: l) l'

theorem Thin.refl : ∀ (l : List Pole), Thin l l
  | [] => Thin.nil
  | _ :: l => Thin.keep rfl (Thin.refl l)

theorem Thin.append {a a' b b' : List Pole} (h1 : Thin a a') (h2 : Thin b b') : Thin (a ++ b) (a' ++ b') := by
  induction h1 with
  | nil => exact h2
  | keep hc _ ih => exact Thin.keep hc ih
  | drop hc _ ih => exact Thin.drop hc ih

/-- Dropping by a test that keeps every call and every `%rtl`. -/
theorem Thin.filter (keep : Pole → Bool) (hk : ∀ q, keep q = false → opCls q = OpCls.plain) :
    ∀ (l : List Pole), Thin l (l.filter keep)
  | [] => Thin.nil
  | q :: l => by
    cases hq : keep q with
    | true => rw [List.filter_cons_of_pos hq]; exact Thin.keep rfl (Thin.filter keep hk l)
    | false => rw [List.filter_cons_of_neg (by simp [hq])]; exact Thin.drop (hk q hq) (Thin.filter keep hk l)

/-- A body with plain ops dropped by place is a thinning of the body. -/
theorem Thin.mfilt : ∀ (l : List Pole) (m : Nat → Bool),
    (∀ k q, l[k]? = some q → m k = false → opCls q = OpCls.plain) → Thin l (mfilt m l)
  | [], _, _ => Thin.nil
  | q :: l, m, hk => by
    have ht := Thin.mfilt l (fun k => m (k + 1)) fun k r hr hm => hk (k + 1) r (by simpa using hr) hm
    cases hq : m 0 with
    | true => rw [mfilt_cons_pos _ _ hq]; exact Thin.keep rfl ht
    | false => rw [mfilt_cons_neg _ _ (by simp [hq])]; exact Thin.drop (hk 0 q rfl hq) ht

/-- **The walk goes through a thinned body as through the body.** -/
theorem rtlGo_thin (R : Shapes) {l l' : List Pole} (h : Thin l l') :
    ∀ (i n : Nat), rtlGo R i n l = true → rtlGo R i n l' = true := by
  induction h with
  | nil => intro i n h; exact h
  | @keep p p' l l' hc _ ih =>
    intro i n h
    rw [rtlGo_cons] at h ⊢
    rw [hc]
    cases e : rtlNext R i n (opCls p) with
    | none => rw [e] at h; cases h
    | some x => rw [e] at h; exact ih _ _ h
  | @drop p l l' hc _ ih =>
    intro i n h
    rw [rtlGo_cons, hc] at h
    cases n with
    | zero => exact ih i 0 h
    | succ n => cases h

/-- The class of an op that is no `%cal`, `%caf` or `%rtl`. -/
theorem opCls_plain {p : Pole} (h : p.opensParts = false) : opCls p = OpCls.plain := by
  cases p <;> first | rfl | simp [Pole.opensParts, Pole.isRtl, Pole.partsOf] at h

/-! ## The blocks of a function -/

/-- **The code is well-formed as to products in parts**, against some table of shapes and for some shape of its
own.  What the passes of `+optimize` need of their input: no `%rtl` stands apart from its call. -/
def RetsAnn (c : Straight Map) : Prop := ∃ (R : Shapes) (s : Rets), RetsWf R s c.blocks

/-- No body begins with a `%rtl`. -/
theorem RetsWf.rtlHead {R : Shapes} {s : Rets} {bl : Map Blob} (h : RetsWf R s bl) :
    ∀ o b, HoonMap.get bl o = some b → rtlHead b.body = false :=
  fun o b hb => (h o b hb).1.rtlHead

/-- Every `%rtl` of a body stands right behind a call or a `%rtl`. -/
theorem RetsWf.rtlAdj {R : Shapes} {s : Rets} {bl : Map Blob} (h : RetsWf R s bl) :
    ∀ o b, HoonMap.get bl o = some b → rtlAdj b.body = true :=
  fun o b hb => (h o b hb).1.rtlAdj

/-- **The clause after a pass, block by block**: every block after comes from a block before whose body it thins
and whose end it keeps as to the shape. -/
theorem RetsWf.of_blocks {R : Shapes} {s : Rets} {bl bl' : Map Blob} (h : RetsWf R s bl)
    (hb : ∀ o b', HoonMap.get bl' o = some b' → ∃ b, HoonMap.get bl o = some b ∧
      (rtlGo R 1 0 b.body = true → rtlGo R 1 0 b'.body = true) ∧
      (retsFin R s b.fin = true → retsFin R s b'.fin = true)) : RetsWf R s bl' := by
  intro o b' hb'
  obtain ⟨b, hb0, h1, h2⟩ := hb o b' hb'
  exact ⟨h1 (h o b hb0).1, h2 (h o b hb0).2⟩

end Opt
end SkaModel
end Formalization
