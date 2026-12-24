import lemmas.Link.Pg.RmSpin

/-!
# The two folds of the `|^` of `+to-straight` by their gates (track PG, run five, 2026-12-24)

The body of the `|^` (Hoon 7148 to 7178) is `+rewrite-input`, then one of two `rep:by` over `blocks`: the renaming
path (the gate of Hoon 7157) and the map path (the gate of Hoon 7165).  The model writes each as a `foldl` over the
keys with `Option.bind` on the accumulator (`renameBlocks`, `mapBlocks`); `repByK_l2` asks for a `foldlM` of a step
at a key.  `tsRenameStep` and `tsMapStep` name the two gates, `renameBlocks_fold` and `mapBlocks_fold` read the model at
those names, and `tsBody` is the body of the `|^` at any state of `gen` (the model's `toStraightF` is it at
`(0, ~)`, by unfolding).  Nothing of the model changes.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- A `foldl` that binds the accumulator at each step is a `foldlM`. -/
theorem tsFoldl_bind {σ κ : Type} (F : Option σ → κ → Option σ) (g : σ → κ → Option σ)
    (hF : ∀ a k, F a k = a.bind fun s => g s k) :
    ∀ (l : List κ) (a : Option σ), l.foldl F a = a.bind fun s => l.foldlM g s := by
  intro l
  induction l with
  | nil => intro a; cases a <;> rfl
  | cons k t ih =>
    intro a
    rw [List.foldl_cons, ih, hF]
    cases a with
    | none => rfl
    | some s => simp only [Option.bind_some, List.foldlM_cons]; rfl

/-- `+bypassable` at a block by its fields, as the tests the Nock makes one after the other (`?=(~ par.b)`,
`?=(~ body.b)`, then the terminator).  The model's `match` on the three at once is reduced by no fact `¬par = []`
of a branch; this text is (a script names this equation in the place of the definition). -/
theorem bypassable_mk (branch : Bool) (par : List Nat) (body : List Pole) (fin : Termin) :
    bypassable branch ⟨par, body, fin⟩ =
      (if par = [] then
        (if body = [] then
          (match fin with
           | Termin.hop t => !branch || t.args.isEmpty
           | _ => false)
         else false)
       else false) := by
  cases par <;> cases body <;> cases fin <;> rfl

/-- The gate of the `rep:by` of the renaming path (Hoon 7157): a block that every jump bypasses is dropped, another
one is renamed and put. -/
def tsRenameStep (bs : TreapMap Hoon.mugF Blob) (ren : Nat → Nat) (k : Nat) (b : Blob)
    (new : TreapMap Hoon.mugF Blob) : Option (TreapMap Hoon.mugF Blob) :=
  (keepBlock bs ren k b).map fun kb =>
    match kb with
    | Option.none => new
    | some b1 => HoonMap.put new k b1

/-- `renameBlocks` of the model, as the fold of its gate over the keys. -/
theorem renameBlocks_fold (bs : TreapMap Hoon.mugF Blob) (ren : Nat → Nat) :
    renameBlocks bs ren = (HoonMapKeys.keys bs).foldlM
      (fun s k => (HoonMap.get bs k).bind fun b => tsRenameStep bs ren k b s) HoonMap.empty := by
  unfold renameBlocks
  refine (tsFoldl_bind _ (fun s k => (HoonMap.get bs k).bind fun b => tsRenameStep bs ren k b s)
    ?_ _ _).trans rfl
  intro a k
  rfl

/-- The gate of the `rep:by` of the map path (Hoon 7165), a step of `RM` (the sample's `gen-acc` is the state). -/
def tsMapStep (rr : Nat → RM (TreapMap Hoon.mugF) Nat) (bs : TreapMap Hoon.mugF Blob) (k : Nat) (b : Blob)
    (new : TreapMap Hoon.mugF Blob) : RM (TreapMap Hoon.mugF) (TreapMap Hoon.mugF Blob) := fun st =>
  if k ≠ 0 ∧ bypassable true b then some (new, st) else
    (rewriteBlob rr bs b st).map fun p => (HoonMap.put new k p.1, p.2)

/-- `mapBlocks` of the model, as the fold of its gate over the keys. -/
theorem mapBlocks_fold (rr : Nat → RM (TreapMap Hoon.mugF) Nat) (bs : TreapMap Hoon.mugF Blob)
    (st0 : Nat × TreapMap Hoon.mugF Nat) :
    mapBlocks rr bs st0 = ((HoonMapKeys.keys bs).foldlM
      (fun (s : TreapMap Hoon.mugF Blob × (Nat × TreapMap Hoon.mugF Nat)) k =>
        (HoonMap.get bs k).bind fun b => tsMapStep rr bs k b s.1 s.2) (HoonMap.empty, st0)).map Prod.fst := by
  unfold mapBlocks
  refine congrArg (Option.map Prod.fst) ((tsFoldl_bind _
    (fun (s : TreapMap Hoon.mugF Blob × (Nat × TreapMap Hoon.mugF Nat)) k =>
      (HoonMap.get bs k).bind fun b => tsMapStep rr bs k b s.1 s.2) ?_ _ _).trans rfl)
  intro a k
  cases a with
  | none => rfl
  | some s =>
    obtain ⟨new, st⟩ := s
    cases hb : HoonMap.get bs k with
    | none => rfl
    | some b =>
      first
        | rfl
        | (simp only [Option.bind_some, tsMapStep]
           first
             | rfl
             | (split <;> first | rfl | (cases rewriteBlob rr bs b st <;> rfl)))

/-- The body of the `|^` of `+to-straight` at a state `g` of `gen`: `+rewrite-input`, `+count-args`, one of the two
folds. -/
def tsBody (cond : TreapMap Hoon.mugF (Nat × List Nat)) (bs : TreapMap Hoon.mugF Blob) (proxies run : Bool)
    (ren : Nat → Nat) (ned : Need) (g : Nat × TreapMap Hoon.mugF Nat) : Option (Straight (TreapMap Hoon.mugF)) :=
  (rewriteInput (rer cond proxies run ren) ned g).bind fun p =>
    (countArgs p.1).bind fun nargs =>
      if run && !proxies then
        (renameBlocks bs ren).map fun new => ⟨p.1, nargs, new⟩
      else
        (mapBlocks (rer cond proxies run ren) bs p.2).map fun new => ⟨p.1, nargs, new⟩

end Link
end Formalization

#print axioms Formalization.Link.mapBlocks_fold
#print axioms Formalization.Link.renameBlocks_fold
