import lemmas.Compiler.CompInlinedL6
import lemmas.Ska.DatFacts

/-!
# The model of `+inlined` keeps `Bake.NoAx0` (track K53, K52's M0)

The four static classes (`OneStat`, `OneTabCls`, `MemDoneStat`, `SweepStat`) are asked of the nomm
`+inlined` RETURNS (`inl b`), and every one of their conjuncts of kind "shape" follows from
`Bake.NoAx0` of that nomm (no `%10` at axis `0`): `Glue.hintOkM_of_noAx0` (the hinted shape),
`softForm_of_scan` (the soft shape), the `%6` lines of `RsClsF`.  The code table's invariant has
`NoAx0` of every ENTRY (`invB_noAx0`, the second conjunct of `CodeAna`'s source).  This file is the
one step between: the walk of `+inlined` copies the axis of a `%10` (line 3381) and puts the nomm of
a callee under a `%7`, so it keeps the predicate.

* `inlWalk_noAx0`: the walk, from `NoAx0` of whatever the recursion `go` returns.
* `inlinedM_noAx0`: the model at any fuel, from `NoAx0` of every nomm of `code`.
* `inlOf_noAx0`, `inlSt_noAx0`: the chain's `inl` (the form the gate records fix).

No pill is read here and no invariant gains a clause.
-/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel SkaModel.Glue SkaModel.Ana SkaModel.Bake SkaModel.PokeM
open Bake

/-- **The walk of `+inlined` keeps `Bake.NoAx0`**, when the recursion at a callee returns only such
nomms. -/
theorem inlWalk_noAx0 {calls : Bell → Bell → Bool} {hot single : Bell → Bool} {go : Bell → Option Nomm}
    (hgo : ∀ c m, go c = some m → NoAx0 m) :
    ∀ (nm m : Nomm), NoAx0 nm → inlWalk calls hot single go nm = some m → NoAx0 m := by
  intro nm
  induction nm with
  | n0 _ => intro m _ h; simp only [inlWalk, Option.some.injEq] at h; subst h; trivial
  | n1 _ => intro m _ h; simp only [inlWalk, Option.some.injEq] at h; subst h; trivial
  | n3 p ihp =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ihp a hn ha
  | n4 p ihp =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ihp a hn ha
  | n11s _ q _ ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ihq a hn ha
  | cons p q ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
  | n5 p q ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
  | n7 p q ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
  | n12 p q ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
  | n11d _ p q _ ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
  | mean p _ q _ _ ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
  | n10 ax p q ihp ihq =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨hn.1, ihp a hn.2.1 ha, ihq d hn.2.2 hd⟩
  | n6 p q r ihp ihq ihr =>
    intro m hn h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    exact ⟨ihp a hn.1 ha, ihq d hn.2.1 hd, ihr e hn.2.2 he⟩
  | n2 p q info ihp ihq =>
    intro m hn h
    cases info with
    | none =>
      simp only [inlWalk, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, d, hd, rfl⟩ := h
      exact ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
    | some ck =>
      obtain ⟨c, k⟩ := ck
      simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      have hcall : NoAx0 (Nomm.n2 a d (some (c, k))) := ⟨ihp a hn.1 ha, ihq d hn.2 hd⟩
      split at h
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨m0, hm0, rfl⟩ := h
        split
        · exact hcall
        · exact ⟨hcall.1, hgo c m0 hm0⟩
      · cases h; exact hcall

/-- **The model of `+inlined` keeps `Bake.NoAx0`** (K52's M0), at any fuel: from `NoAx0` of every
nomm of the code table. -/
theorem inlinedM_noAx0 {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {hot single : Bell → Bool}
    (hcode : ∀ c n, code c = some n → NoAx0 n) :
    ∀ (f : Nat) (b : Bell) (nm : Nomm), inlinedM code calls hot single f b = some nm → NoAx0 nm := by
  intro f
  induction f with
  | zero => intro b nm h; simp [inlinedM] at h
  | succ f ih =>
    intro b nm h
    simp only [inlinedM, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, hw⟩ := h
    exact inlWalk_noAx0 (fun c m hm => ih c m hm) n nm (hcode b n hn) hw

/-- The chain's `inl` (`inlOf`) answers only with `NoAx0` nomms. -/
theorem inlOf_noAx0 {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {hot single : Bell → Bool}
    (hcode : ∀ c n, code c = some n → NoAx0 n) {k : Noun} {nm : Nomm}
    (h : inlOf code calls hot single k = some nm) : NoAx0 nm := by
  obtain ⟨b, f, -, hm⟩ := inlOf_M h
  exact inlinedM_noAx0 hcode f b nm hm

/-- **`inlSt` of a table whose entries have no `%10` at axis `0` answers only with such nomms**
(K52's M0 in the form the gate records use; the premise is `invB_noAx0` at a state of the
invariant, the second conjunct of what `CodeAna` is proved from). -/
theorem inlSt_noAx0 {T : FinMap Bell (VarEntry FinMap)}
    (hT : ∀ c e, FinMap.get T c = some e → NoAx0 e.nomm) {k : Noun} {nm : Nomm}
    (h : inlSt T k = some nm) : NoAx0 nm := by
  refine inlOf_noAx0 (fun c n hc => ?_) h
  unfold nmOf at hc
  cases he : FinMap.get T c with
  | none => simp [he] at hc
  | some e => simp only [he, Option.map, Option.some.injEq] at hc; subst hc; exact hT c e he

#check @inlWalk_noAx0
#check @inlinedM_noAx0
#check @inlOf_noAx0
#check @inlSt_noAx0
#print axioms inlSt_noAx0

end Compiler
end Formalization
