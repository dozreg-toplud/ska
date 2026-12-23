import lemmas.Link.ModelEq.MiddleJug
import lemmas.Link.Lib.All
import lemmas.Link.State.Inj

/-!
# `+remove-empty-middle`: what the entries of its bells name (track L2M, run three)

The twins of `lemmas/Link/ModelEq/MiddleJug.lean` are on any treap `M`; the Nock run is linked at `FinMap` with the
library links of `lemmas/Link/Lib` (`putJuT_l2`, `getJuT_l2`, `delInT_l2`), which speak of `putJuB` / `getJuB` (the
bodies of the model's `Jug.putJu` / `Jug.getJu`, equal by `rfl`).  This file has the test of the gate that
`+rewrite-hop` hands to `+levy` as a function of its own, and the equations that bring the library's forms to the
twins'.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-- The gate of `+levy` in `+rewrite-hop`: `=(~ (~(del in (~(get ju readers) p)) there.j))`. -/
noncomputable def rdTestT (rd : FinMap Nat (FinMap Nat Unit)) (p t : Nat) : Bool :=
  (Treap.tap (Treap.del (getJu rd p) t)).isEmpty

/-! ## The library links of the jug and of the set at atom keys

The links of track LIB (`getJuT_l2`, `putJuT_l2`, `delInT_l2`) are stated at `TKey.enc k`; the run of these bells
holds `A k` (the encoder of the molds `@uvre`, `@uwoo`, and the instance `csTKeyNat` has `enc = A`).  The same
links with the key written as the run has it: `simp` finds them. -/

theorem getJuA_l2 (lib : Lib) (m : FinMap Nat (FinMap Nat Unit)) (k : Nat) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C (A k) (C B (C (jugN m) layer2)))) ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJu m k))) := by
  have h := getJuT_l2 lib (fun s : FinMap Nat Unit => Treap.setNoun s) m k B gul tr
  rw [getJuT_set] at h
  exact h

theorem putJuA_l2 (lib : Lib) (a : FinMap Nat (FinMap Nat Unit)) (k v : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C (A k) (A v)) (C ju.battery (C (jugN a) layer2)))) ju.put.battery
      = some (Tone.zero (jugN (putJuB a k v))) :=
  putJuT_l2 lib a k v gul tr

theorem delInA_l2 (lib : Lib) (s : FinMap Nat Unit) (k : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.del.battery (C (A k) (C in.battery (C (Treap.setNoun s) layer2)))) in.del.battery
      = some (Tone.zero (Treap.setNoun (Treap.del s k))) :=
  delInT_l2 lib s k gul tr

theorem putJu_eq_B (a : FinMap Nat (FinMap Nat Unit)) (k v : Nat) : putJuB a k v = putJu a k v := rfl

/-- The test `=(~ s)` on the noun of a set is the test on its members. -/
theorem rdTest_noun (s : FinMap Nat Unit) : (A 0 = Treap.setNoun s) ↔ (Treap.tap s).isEmpty = true := by
  rw [eq_comm]; exact fs_nil_iff s

/-- The members are none exactly where the noun is `~`: the form `simp` uses at the end of a run. -/
theorem rdTest_tap (s : FinMap Nat Unit) : Treap.tap s = [] ↔ A 0 = Treap.setNoun s := by
  rw [rdTest_noun, List.isEmpty_iff]

/-- `=(~ s)` as the run leaves it (the loobean of Nock 5 against `~`), on the noun of a set. -/
theorem rdTest_if (s : FinMap Nat Unit) :
    (if A 0 = Treap.setNoun s then Treap.setNoun s else A 1) = flag ((Treap.tap s).isEmpty) := by
  by_cases h : A 0 = Treap.setNoun s
  · rw [if_pos h, (rdTest_noun s).1 h, ← h]; rfl
  · rw [if_neg h]
    have e : (Treap.tap s).isEmpty = false := by
      cases e : (Treap.tap s).isEmpty with
      | false => rfl
      | true => exact absurd ((rdTest_noun s).2 e) h
    rw [e]; rfl

/-- `+gut:by` with the default `a` itself, as `pass` of `+rewrite-hop` calls it. -/
theorem passArg_noun (o : Option (Option Nat)) (v : Nat) :
    (o.map (unitNoun A)).getD (C (A 0) (A v)) = unitNoun A (o.getD (some v)) := by
  cases o <;> rfl

/-- The list that `+turn` of `pass` returns is the model's `map`. -/
theorem listNoun_pass (s : TreapMap mugF (Option Nat)) (l : List (Option Nat)) :
    listNoun (fun a => unitNoun A (passArgT s a)) l = listNoun (unitNoun A) (l.map (passArgT s)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listNoun, List.map_cons, ih]

/-! ## `+rewrite-hop` in the shape of its Nock

`rewriteHopT` at the treaps of the pill link, with the test of `+levy` written as the gate's function `rdTestT` and
the branches in the Hoon's order (`?.  (levy ..)  j`): the hypothesis of the generated proof then reads as the run
does. -/

/-- **`+rewrite-hop`** as the entries state it. -/
noncomputable def rewriteHopL (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) : Nat → Jmp → Option Jmp
  | 0, _ => none
  | n + 1, j =>
    (HoonMap.get bl j.there).bind fun nex =>
      if nex.body ≠ [] then some j else
      match nex.fin with
      | Termin.hop t =>
        if nex.par.all (fun p => rdTestT rd p j.there) then
          (mkSubT nex.par j.args (HoonMap.empty : TreapMap mugF (Option Nat))).bind fun s =>
            rewriteHopL bl rd n ⟨t.args.map (passArgT s), t.there⟩
        else some j
      | _ => some j

/-- **The function of the entries IS the twin.** -/
theorem rewriteHopL_eq (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) :
    ∀ (n : Nat) (j : Jmp), rewriteHopL bl rd n j = rewriteHopT bl rd n j
  | 0, _ => rfl
  | n + 1, j => by
      rw [rewriteHopL, rewriteHopT]
      congr 1
      funext nex
      obtain ⟨par, body, fin⟩ := nex
      dsimp only
      by_cases hb : body ≠ []
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
        cases fin <;> try rfl
        dsimp only [rdTestT]
        by_cases h : (par.all fun p => (Treap.tap (Treap.del (getJu rd p) j.there)).isEmpty) = true <;>
          simp [h, rewriteHopL_eq bl rd n]

/-! ## The gate of the main loop

`|=  [[o=@uwoo b=blob] changed=_| new=(map @uwoo blob)]`: the new terminator by `+rewrite-jump` / `+rewrite-hop`,
then `[|(changed !=(new-fin fin.b)) (~(put by new) o b(fin new-fin))]`. -/

/-- The new terminator of one block, with `rewriteHopL`. -/
noncomputable def middleFinL (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (fuel : Nat) :
    Termin → Option Termin
  | Termin.clq s z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.clq s z' o'
  | Termin.eqq l r z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.eqq l r z' o'
  | Termin.brn s z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.brn s z' o'
  | Termin.brz s z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.brz s z' o'
  | Termin.hop t => (rewriteHopL bl rd fuel t).map Termin.hop
  | f => some f

theorem middleFinL_eq (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (fuel : Nat) (t : Termin) :
    middleFinL bl rd fuel t = middleFinT bl rd fuel t := by
  cases t <;> simp [middleFinL, middleFinT, rewriteHopL_eq]

/-- The gate that the main loop hands to `+rep:by`, at a key with its block. -/
noncomputable def middleStepL (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (fuel : Nat)
    (o : Nat) (b : Blob) (changed : Bool) (new : TreapMap mugF Blob) : Option (Bool × TreapMap mugF Blob) :=
  (middleFinL bl rd fuel b.fin).map fun f' =>
    (changed || decide (f' ≠ b.fin), HoonMap.put new o { b with fin := f' })

/-- Two terminators with the same noun are the same (`!=(new-fin fin.b)` is a test on nouns). -/
theorem termin_noun_eq (a b : Termin) : a.toNoun = b.toNoun ↔ a = b := by
  constructor
  · intro h
    have e := congrArg State.Dec.terminDec h
    rwa [State.Dec.terminDec_toNoun, State.Dec.terminDec_toNoun] at e
  · rintro rfl; rfl

/-- **`+put:by`** of a block whose noun the run has opened: the terminator's noun is any noun `x` with
`x = f.toNoun` (a side condition that `rfl` closes at a constructor written out). -/
theorem putByBlob_l2 (lib : Lib) (m : TreapMap mugF Blob) (k : Nat) (b : Blob) (x : Noun) (f : Termin)
    (hx : x = f.toNoun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (C (listNoun A b.par) (C (listNoun Pole.toNoun b.body) x)))
        (C by.battery (C (HoonMap.toNoun Blob.toNoun m) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k { b with fin := f }))) := by
  subst hx
  exact putBy_l2 lib Blob.toNoun m k { b with fin := f } gul tr

/-- The loop of `+remove-empty-middle` (the arm `$` of its `|^`) over a list of keys: the fold of the main gate. -/
noncomputable def middleLoopK (keys : List Nat) (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit))
    (fuel : Nat) : Option (Bool × TreapMap mugF Blob) :=
  keys.foldlM (fun s k => (HoonMap.get bl k).bind fun b => middleStepL bl rd fuel k b s.1 s.2)
    (false, HoonMap.empty)

/-- **The arm `$` of the `|^`** as its entry states it: `+rep:by` of the main gate over `blocks`. -/
noncomputable def middleLoopL (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit)) (fuel : Nat) :
    Option (Bool × TreapMap mugF Blob) :=
  middleLoopK (HoonMapKeys.keys bl) bl rd fuel

/-- A fold of a partial step written with `bind` on the state is the monadic fold. -/
theorem foldl_bind_foldlM {σ κ : Type} (g : κ → σ → Option σ) : ∀ (l : List κ) (a : Option σ),
    l.foldl (fun acc o => acc.bind (g o)) a = a.bind fun a => l.foldlM (fun s k => g k s) a
  | [], a => by cases a <;> rfl
  | k :: l, a => by
      rw [List.foldl_cons, foldl_bind_foldlM g l]
      cases a with
      | none => rfl
      | some a => simp [List.foldlM_cons]

/-- **The loop of the entries is the fold of the twin** (`removeEmptyMiddleT` of `MiddleJug.lean` is this fold
at the keys of `blocks` and at `readersT`). -/
theorem middleLoopK_eq (keys : List Nat) (bl : TreapMap mugF Blob) (rd : FinMap Nat (FinMap Nat Unit))
    (fuel : Nat) :
    middleLoopK keys bl rd fuel
      = keys.foldl (fun acc o =>
          acc.bind fun (ch, nw) => (HoonMap.get bl o).bind fun b =>
            (middleFinT bl rd fuel b.fin).map fun f' =>
              (ch || decide (f' ≠ b.fin), HoonMap.put nw o { b with fin := f' }))
          (some (false, HoonMap.empty)) := by
  have e := foldl_bind_foldlM
    (fun (k : Nat) (s : Bool × TreapMap mugF Blob) =>
      (HoonMap.get bl k).bind fun b => middleStepL bl rd fuel k b s.1 s.2) keys (some (false, HoonMap.empty))
  rw [Option.bind_some] at e
  unfold middleLoopK
  rw [← e]
  congr 1
  funext acc o
  cases acc with
  | none => rfl
  | some s =>
    obtain ⟨ch, nw⟩ := s
    simp only [Option.bind_some, middleStepL, middleFinL_eq]

end Link
end Formalization

#print axioms Formalization.Link.rewriteHopL_eq
#print axioms Formalization.Link.middleFinL_eq
#print axioms Formalization.Link.termin_noun_eq
#print axioms Formalization.Link.rdTest_if
#print axioms Formalization.Link.getJuA_l2
#print axioms Formalization.Link.putJuA_l2
#print axioms Formalization.Link.delInA_l2
#print axioms Formalization.Link.putByBlob_l2
#print axioms Formalization.Link.middleLoopK_eq
