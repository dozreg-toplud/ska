import lemmas.Link.ModelEq.JabLink
import lemmas.Link.Mold.Soft
import lemmas.Link.Mold.SoftCall
import lemmas.Run.Model.Ska.CompLazyRun

/-!
# `+jab:by` at the lenses of the code-emitting door (track L2M, run six)

`lemmas/Link/ModelEq/JabLink.lean` has the link of `+jab:by` on a map of the model (`jabBy_l2`, and the three forms
a script uses: `jabByR_l2`, `jabByV_l2`, `jabByP_l2`).  Here: the link at each lens of the door `+comp`, in the form
that an entry of the spec table rewrites with.

HOW AN ENTRY USES `+jab:by` (three `alts`, then one per lens; `ENC` the encoder of the map's values):

1. The arm `jab` is wet: where it is pulled, the bunt of its sample reads the root of the map (`?>(?=(^ a)
   p.n.a)`).  With the model's hypothesis `HoonMap.get m k = some v` in the context (the model reads the key
   before it writes: the split of its hypothesis leaves it), these three answer the reads:
       '(rw [wut_hoonMap ENC _ _ _ (by assumption)])',
       '(rw [slot4_tr ENC _ _ _ (by assumption)])',
       '(rw [slot5_tr ENC _ _ _ (by assumption)])',
2. The call itself is a row with no arm name, so it is rewritten by `erw` with the lens' own theorem `jabX_l2`,
   stated with the gate's context WRITTEN OUT as far as the lens reads it: the rewrite then fixes the lens'
   parameters (`src`, `ned`, .. of `jabSoftReq_l2`), which the left side of `jabByR_l2` alone does not name.
       '(erw [jabX_l2 lib]; (case h => assumption); (case hg => (intro i gul tr; cases i; l2_simp [slotLit, ..]; done)))',
   `hg` is the lens' Nock run on the encoder at a constructor (the `simp` names of the mold line of the value).
3. A lens that may crash (`lens-hop` of `+sect`: `?>  ?=(%hop -.fin.b)`), where the model has `F v = some v'`
   (`jabBlock o (lensHop args)`): `jabByP_l2 lib ENC F`, `(case hf => assumption)` after `(case h => assumption)`,
   and `hg` is asked only where `F` returns: `intro i i' hi gul tr`, open `F` in `hi`, then the run.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock Pill Hoon Compiler SkaModel SkaModel.Comp

set_option linter.unusedVariables false

/-- **`+jab:by` at the lens of `+soft-ask`** (Hoon 5409: `|=(s=soft-call s(req [[src ned at pre] req.s]))`, on
`soft.gen`).  The gate's context is the subject of `+soft-ask` under its two pushes: `[at pre]`, `p`, then the gate
of the arm with the sample `[l src ned x]`. -/
theorem jabSoftReq_l2 (lib : Lib) (m : TreapMap mugF SoftCall) (k src node pre : Nat) (ned : Need) (v : SoftCall)
    (fp fs p fa l x c1 gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : SoftCall) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fp (C (softCallNoun i)
        (C (C (A node) (A pre)) (C p (C fa (C (C l (C (A src) (C (needNoun ned) x))) c1)))))) fp
      = some (Tone.zero (softCallNoun { i with req := (src, ned, node, pre) :: i.req }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs
        (C (C (A node) (A pre)) (C p (C fa (C (C l (C (A src) (C (needNoun ned) x))) c1)))))))
      (C by.battery (C (HoonMap.toNoun softCallNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun softCallNoun
          (HoonMap.put m k { v with req := (src, ned, node, pre) :: v.req }))) :=
  jabByR_l2 lib softCallNoun (fun i => { i with req := (src, ned, node, pre) :: i.req }) m k v fp fs _ gul tr h hg

/-- **`+jab:by` at the lens `|=(blob +<(par tar.args))` of `+sect`** (Hoon 6035, on `blocks.gen`): the new
parameters `par` are named by the caller (`(par := ..)`: the gate reads them from the subject of `+sect`). -/
theorem jabBlockPar_l2 (lib : Lib) (m : TreapMap mugF Blob) (k : Nat) (v : Blob) (par : List Nat)
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v)
    (hg : ∀ (i : Blob) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C i.toNoun fc)) fp
      = some (Tone.zero (Blob.toNoun { i with par := par }))) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc)))
      (C by.battery (C (HoonMap.toNoun Blob.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k { v with par := par }))) :=
  jabByR_l2 lib Blob.toNoun (fun i => { i with par := par }) m k v fp fs _ gul tr h hg

/-- **`+jab:by` at `lens-hop` of `+sect`** (Hoon 6036: `|=(args) |=(b=blob ?>(?=(%hop -.fin.b)) b(args.t.fin
args))`, on `blocks.gen`): the model's `lensHop args v = some v'` picks the value. -/
theorem jabBlockHop_l2 (lib : Lib) (m : TreapMap mugF Blob) (k : Nat) (v v' : Blob) (args : List (Option Nat))
    (fp fs fc gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v) (hf : lensHop args v = some v')
    (hg : ∀ (i i' : Blob), lensHop args i = some i' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fp (C i.toNoun fc)) fp = some (Tone.zero i'.toNoun)) :
    minkR lib gul tr (C by.jab.battery (C (C (A k) (C fp (C fs fc)))
      (C by.battery (C (HoonMap.toNoun Blob.toNoun m) layer2)))) by.jab.battery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (HoonMap.put m k v'))) :=
  jabByP_l2 lib Blob.toNoun (lensHop args) m k v v' fp fs fc gul tr h hf hg

/-- What `lensHop` returns, by the constructor (for the `hg` of `jabBlockHop_l2`). -/
theorem lensHop_some {args : List (Option Nat)} {i i' : Blob} (h : lensHop args i = some i') :
    ∃ t, i.fin = Termin.hop t ∧ i' = { i with fin := Termin.hop { t with args := args } } := by
  unfold lensHop at h
  split at h
  · rename_i t ht
    exact ⟨t, ht, (Option.some.inj h).symm⟩
  · cases h

end Link
end Formalization

#print axioms Formalization.Link.jabSoftReq_l2
#print axioms Formalization.Link.jabBlockPar_l2
#print axioms Formalization.Link.jabBlockHop_l2
#print axioms Formalization.Link.lensHop_some
