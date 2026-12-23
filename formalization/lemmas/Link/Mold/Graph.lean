import lemmas.Link.L2Base
import lemmas.Link.Mold.Identity
import lemmas.Link.Mold.Nomm
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Link.StdLib
import lemmas.Compiler.TreapKey
import lemmas.Ska.Analysis
import lemmas.Compiler.GitMi

/-!
# The molds `datum`, `callgraph`, `memo` of the analysis (helper k1)

Hoon lines 650..720 (`+$  datum`, `+$  callgraph`, `+$  memo`).  The model's types are those of `lemmas/Ska/Analysis.lean` at
the treap `FinMap`: `Ana.FDatum FinMap`, `Ana.Callgraph FinMap`, `Ana.Memo FinMap`, the encoders `FDatum.toNoun`,
`Treap.toNoun FDatum.toNoun`, `memoNoun`.  A map stays folded: the links of `+by` are stated on it.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler

/-- THE ENCODER BY CONSTRUCTOR. -/
theorem fdatumNoun_mk (cs : FinMap CalleeEntry Unit) (n : Nomm) (less : Sock) (indi seek : Cape) (prod : Sock) (map : Noun)
    (area : Option Noun) :
    (FDatum.mk cs n less indi seek prod map area : FDatum FinMap).toNoun =
      C (Treap.setNoun cs) (C n.toNoun (C less.toNoun (C indi.toNoun (C seek.toNoun
        (C (C prod.toNoun map) (unitNoun (fun x => x) area)))))) := rfl

theorem fdatumNoun_wut (d : FDatum FinMap) : wut d.toNoun = A 0 := rfl

theorem fdatumNoun_ne_atom (d : FDatum FinMap) (a : Nat) : d.toNoun ≠ A a := by
  cases d; simp [FDatum.toNoun, A, C]

/-- An entry of the memo, `[id=identity d=datum]`. -/
theorem entryNoun_mk (i : Ident) (d : FDatum FinMap) : entryNoun (i, d) = C (identNoun i) d.toNoun := rfl

/-- `*datum` as the pill has it. -/
theorem fdatumNoun_bunt : (FDatum.bunt : FDatum FinMap).toNoun =
    C (A 0) (C (Nomm.n0 0).toNoun (C Sock.dunno.toNoun (C (A 1) (C (A 1) (C (C Sock.void.toNoun (A 0)) (A 0)))))) := by
  unfold FDatum.bunt
  rw [fdatumNoun_mk, fs_empty]
  rfl

/-- `+git-g`: `+gut:by` with the default `*datum`, the pill's constant. -/
theorem gutT_bunt (g : Callgraph FinMap) (i : Ident) :
    ((Treap.get g i).map FDatum.toNoun).getD Pill.nhb414e1ff0c5f = (Treap.gut g i FDatum.bunt).toNoun := by
  have h : Pill.nhb414e1ff0c5f = (FDatum.bunt : FDatum FinMap).toNoun := by rw [fdatumNoun_bunt]; rfl
  rw [h, gutT_enc]

/-- The noun of an empty map of the driver is `~`. -/
theorem fm_empty {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) :
    Treap.toNoun f (Treap.empty : FinMap κ ν) = A 0 := by
  show (FinMap.empty : FinMap κ ν).toNoun f = A 0
  unfold FinMap.toNoun
  generalize (FinMap.empty : FinMap κ ν).supp = l
  induction l with
  | nil => rfl
  | cons k l ih => simpa [List.foldl, FinMap.step, FinMap.empty] using ih

/-- `+gut:by` with the default `~` where the values are maps. -/
theorem gutT_nil {κ κ' ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq κ'] [TKey κ'] (f : ν → Noun) (m : FinMap κ (FinMap κ' ν)) (k : κ) :
    ((Treap.get m k).map (Treap.toNoun f)).getD (A 0) = Treap.toNoun f (Treap.gut m k Treap.empty) := by
  rw [← fm_empty (κ := κ') f, gutT_enc]

/-! ## The links of `+by` at the key types of the analysis

`gutByT_l2`, `putByT_l2`, `delByT_l2` (`lemmas/Link/Lib/MapOps.lean`) name a key by `TKey.enc k`, which a rewrite does not
find in the encoder written out: the same links in the form a run meets. -/

section keys

variable {ν : Type}

theorem gutI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (d gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.gut.battery (C (C (identNoun k) d) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.gut.battery = some (Tone.zero (((Treap.get m k).map f).getD d)) := gutByT_l2 lib f m k d gul tr

theorem gutN_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (d gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.gut.battery (C (C k d) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.gut.battery = some (Tone.zero (((Treap.get m k).map f).getD d)) := gutByT_l2 lib f m k d gul tr

theorem delI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.del.battery (C (identNoun k) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.del.battery = some (Tone.zero (Treap.toNoun f (Treap.del m k))) := delByT_l2 lib f m k gul tr

theorem putI_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C (identNoun k) (f v)) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) := putByT_l2 lib f m k v gul tr

theorem putN_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C k (f v)) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) := putByT_l2 lib f m k v gul tr

theorem putS_l2 (lib : Lib) (f : ν → Noun) (m : FinMap Sock ν) (k : Sock) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C k.toNoun (f v)) (C Pill.by.battery (C (Treap.toNoun f m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) := putByT_l2 lib f m k v gul tr

/-- The inner put of `+put:mi`: the entry `[id d]` as the run builds it. -/
theorem putE_l2 (lib : Lib) (m : FinMap Sock (Ident × FDatum FinMap)) (k : Sock) (i : Ident) (d : FDatum FinMap) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.put.battery (C (C k.toNoun (C (identNoun i) d.toNoun)) (C Pill.by.battery (C (Treap.toNoun entryNoun m) Pill.layer2))))
      Pill.by.put.battery = some (Tone.zero (Treap.toNoun entryNoun (Treap.put m k (i, d)))) := putByT_l2 lib entryNoun m k (i, d) gul tr

end keys

/-! ## `+git:mi`: its loop over the entries -/

/-- An element of `~(tap by (gut m f))`: `[code-requirement [identity datum]]`. -/
noncomputable def gitElem (e : Sock × (Ident × FDatum FinMap)) : Noun := C e.1.toNoun (entryNoun e.2)

theorem gitElem_mk (k : Sock) (i : Ident) (d : FDatum FinMap) : gitElem (k, (i, d)) = C k.toNoun (C (identNoun i) d.toNoun) := rfl

/-- `gitLoop` with the test (`hitTest`) taken apart: the two calls of `+huge:so` in the Hoon's order. -/
def gitLoopR (s : Sock) : List (Sock × (Ident × FDatum FinMap)) → Option (Option (Ident × FDatum FinMap))
  | [] => some none
  | (_, (i, d)) :: es =>
    match So.huge d.less s with
    | none => none
    | some false => gitLoopR s es
    | some true =>
      match So.huge (Ca.app d.indi s) (Ca.app d.indi i.1) with
      | none => none
      | some false => gitLoopR s es
      | some true => some (some (i, { d with prod := (patchProd d.prod d.map s).sock, map := (patchProd d.prod d.map s).src }))

theorem gitLoopR_eq (s : Sock) : ∀ es : List (Sock × (Ident × FDatum FinMap)), gitLoop s es = gitLoopR s es
  | [] => rfl
  | (k, (i, d)) :: es => by
    have ih := gitLoopR_eq s es
    unfold gitLoop gitLoopR hitTest
    simp only [FDatum.core]
    cases h1 : So.huge d.less s with
    | none => rfl
    | some b1 =>
      cases b1 with
      | false => simpa using ih
      | true =>
        cases h2 : So.huge (Ca.app d.indi s) (Ca.app d.indi i.1) with
        | none => simp [h2]
        | some b2 => cases b2 <;> simp [h2, ih]

/-- The noun of an annotated sock by its fields. -/
theorem annoNoun_eq (a : Anno) : a.toNoun = C a.sock.toNoun a.src := by cases a; rfl

/-- `~(tap by (gut m f))` as the list of the model. -/
theorem tapGit_l2 (lib : Lib) (m : FinMap Sock (Ident × FDatum FinMap)) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.battery (C (Treap.toNoun entryNoun m) ctx)) Pill.by.tap.arm
      = some (Tone.zero (listNoun gitElem (Treap.tap m))) := by
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (tap_inner ctx m)

end Link
end Formalization

#print axioms Formalization.Link.fdatumNoun_bunt
#print axioms Formalization.Link.gutT_nil
#print axioms Formalization.Link.gutT_bunt
