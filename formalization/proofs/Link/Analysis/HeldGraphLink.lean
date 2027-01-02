import proofs.Sound.Analysis.HeldGraph
import proofs.Link.Molds.Bell
import proofs.Link.Library.MapOps
import proofs.Link.Library.Keys
import proofs.Link.Hoon.TreapKey
import proofs.Link.State.StateEncoders
import proofs.Link.Restated.AliasLink

/-!
# The nouns of `+held-graph`, and its two loops as the run has them

`baked` is a map of bells to `[nomm calls seek]` (`bakedNoun`), the product a map of bells to `[hel fre]`
(`Frame.heldNoun`), both at the driver's treap.  `heldStepR` is the gate of the `+roll` (`Held.heldStep`) by its cases in
the order of the run, `heldLoopR` the queue (`Held.heldLoop`) with that gate.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

/-- `[=nomm calls=(set bell) seek=cape]`: an entry of `baked` (its flags are the model's). -/
noncomputable def bakedNoun (e : Bake.VarEntry FinMap) : Noun :=
  C e.nomm.toNoun (C (FinMap.setNoun e.calls) e.seek.toNoun)

/-- **The gate of the `+roll` of `+held-graph`**, by its cases. -/
noncomputable def heldStepR (root b : Bell) (h f : Cape) (changed : List Bell) (hel : FinMap Bell (Cape × Cape)) :
    List Bell × FinMap Bell (Cape × Cape) :=
  if b = root then (changed, hel) else
  match Treap.get hel b with
  | none => (b :: changed, Treap.put hel b (h, f))
  | some (oh, of) =>
    if Held.cutHeld oh h = oh ∧ Held.cutHeld of f = of then (changed, hel)
    else if Held.cutHeld oh h = oh then (changed, Treap.put hel b (Held.cutHeld oh h, Held.cutHeld of f))
    else (b :: changed, Treap.put hel b (Held.cutHeld oh h, Held.cutHeld of f))

theorem heldStepR_eq (root : Bell) (acc : List Bell × FinMap Bell (Cape × Cape)) (s : Bell × Cape × Cape) :
    Held.heldStep root acc s = heldStepR root s.1 s.2.1 s.2.2 acc.1 acc.2 := by
  obtain ⟨b, h, f⟩ := s
  obtain ⟨changed, hel⟩ := acc
  unfold Held.heldStep heldStepR
  by_cases hr : b = root
  · simp [hr]
  · rcases ho : Treap.get hel b with _ | ⟨oh, of⟩
    · simp [hr, ho]
    · simp [hr, ho, Prod.ext_iff]

/-- **The queue of `+held-graph`**, with the gate above. -/
noncomputable def heldLoopR (root : Bell) (baked : FinMap Bell (Bake.VarEntry FinMap)) :
    Nat → List Bell → FinMap Bell (Cape × Cape) → Option (FinMap Bell (Cape × Cape))
  | 0, _, _ => none
  | _ + 1, [], hel => some hel
  | n + 1, i :: t, hel =>
    match Treap.get baked i with
    | none => heldLoopR root baked n t hel
    | some ent =>
      (Held.heftSites ent.nomm (Treap.gut hel i (Cape.no, Cape.no)).1 Cape.no []).bind fun sites =>
        heldLoopR root baked n
          (t ++ (sites.foldl (fun s p => heldStepR root p.1 p.2.1 p.2.2 s.1 s.2) ([], hel)).1)
          (sites.foldl (fun s p => heldStepR root p.1 p.2.1 p.2.2 s.1 s.2) ([], hel)).2

theorem heldLoopR_eq (root : Bell) (baked : FinMap Bell (Bake.VarEntry FinMap)) :
    ∀ (n : Nat) (q : List Bell) (hel : FinMap Bell (Cape × Cape)),
      Held.heldLoop root baked n q hel = heldLoopR root baked n q hel := by
  have e : Held.heldStep (M := FinMap) root = fun s p => heldStepR root p.1 p.2.1 p.2.2 s.1 s.2 := by
    funext s p; exact heldStepR_eq root s p
  intro n
  induction n with
  | zero => intro q hel; rfl
  | succ n ih =>
    intro q hel
    cases q with
    | nil => rfl
    | cons i t =>
      simp only [Held.heldLoop, heldLoopR]
      cases Treap.get baked i with
      | none => exact ih _ _
      | some ent => simp only [e, ih]

/-- `(~(gut by hel) i [hel=| fre=|])`. -/
theorem gutHeld_enc (o : Option (Cape × Cape)) :
    (o.map Frame.heldNoun).getD (C (A 1) (A 1)) = C (o.getD (Cape.no, Cape.no)).1.toNoun (o.getD (Cape.no, Cape.no)).2.toNoun := by
  cases o <;> rfl

/-- **`+put:by`** into the map of what the sites hold, the entry by its two capes. -/
theorem putHeld_link (lib : Lib) (m : FinMap Bell (Cape × Cape)) (k : Bell) (h f : Cape) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C k.toNoun (C h.toNoun f.toNoun))
        (C by.battery (C (FinMap.toNoun Frame.heldNoun m) layer2)))) by.put.battery
      = some (Tone.zero (FinMap.toNoun Frame.heldNoun (Treap.put m k (h, f)))) :=
  putByT_link lib Frame.heldNoun m k (h, f) gul tr

/-- The Nock of `+$  cape`, written out (`capeArm` makes its gate). -/
def capeForm : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) (C (A 0) (A 0))))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))

/-- The bunt of `cape`: its Nock on the sample `|`. -/
theorem capeBunt_run (lib : Lib) (s gul : Noun) (tr : Trace) :
    minkR lib gul tr (C capeForm (C (A 1) s)) capeForm = some (Tone.zero (A 1)) :=
  minkR_of_nock lib gul tr (by simp [nock_exec, capeForm])

/-- The Nock of a mold `(list a)`, `x` its branch for a cell. -/
def listForm (x : Noun) : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C x
      (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 0) (A 0))))))))
    (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

/-- The bunt of a list: the Nock of the mold on the sample `~`. -/
theorem listBunt_run (lib : Lib) (x s gul : Noun) (tr : Trace) :
    minkR lib gul tr (C (listForm x) (C (A 0) s)) (listForm x) = some (Tone.zero (A 0)) :=
  minkR_of_nock lib gul tr (by simp [nock_exec, listForm])

/-- **The `+roll` over the sites** (`rollT_link` at the start `[~ hel]`, written with its `~`). -/
theorem rollHeld_link (lib : Lib) {α : Type} (pn : α → Noun) (toN : List Bell × FinMap Bell (Cape × Cape) → Noun)
    (f : α → List Bell × FinMap Bell (Cape × Cape) → List Bell × FinMap Bell (Cape × Cape))
    {L : List α} {hel : FinMap Bell (Cape × Cape)} {xl bp e bc c : Noun} (hl : xl = listNoun pn L)
    (hx : C (A 0) (FinMap.toNoun Frame.heldNoun hel) = toN ([], hel))
    (hf : ∀ p ∈ L, ∀ s, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (pn p) (toN s)) bc)) bp = some (Tone.zero (toN (f p s))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C roll.battery (C (C xl (C bp (C (C e (C (A 0) (FinMap.toNoun Frame.heldNoun hel))) bc))) c))
      roll.battery = some (Tone.zero (toN (L.foldl (fun s p => f p s) ([], hel)))) :=
  rollT_link lib pn toN f hl hx hf gul tr

/-- The first map of `+held-graph`: `[[root | |] ~ ~]`. -/
theorem held0_noun (root : Bell) :
    FinMap.toNoun Frame.heldNoun (Treap.put (Treap.empty : FinMap Bell (Cape × Cape)) root (Cape.no, Cape.no))
      = C (C root.toNoun (C (A 1) (A 1))) (C (A 0) (A 0)) := by
  have h := FinMap.putF_toNoun Frame.heldNoun (Treap.empty : FinMap Bell (Cape × Cape)) root (Cape.no, Cape.no)
  have e0 : FinMap.toNoun Frame.heldNoun (Treap.empty : FinMap Bell (Cape × Cape)) = A 0 :=
    State.toNoun_empty _
  rw [e0] at h
  have e : putF mugF (TKey.enc root) (Frame.heldNoun (Cape.no, Cape.no)) (A 0)
      = some (C (C root.toNoun (C (A 1) (A 1))) (C (A 0) (A 0))) := by
    first | rfl | (simp [putF, Frame.heldNoun, Cape.toNoun]; rfl)
  exact (Option.some.inj (e.symm.trans h)).symm

end Link
end Formalization
