import proofs.Link.Compile.RetsSccN
import proofs.Link.Compile.HotGate
import proofs.Link.Compile.Forms
import proofs.Link.Restated.PoleBunt

/-!
# What the second facts of `+rets-scc` name

The entries (`proofs/generated/tools/linkgen/spec-42.txt`) link the bells of `+rets-scc` with the functions of
`RetsSccN.lean`.  Here stand the facts about nouns that a run needs beside them: where `sccs`, `rets` and `inl`
are in `comp-cache` and what an edit there makes, and `has:by`, `gas:by` on maps whose keys are bells, with the
encoders written as an entry writes them (as `gutByB_link` in `Callee.lean`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck

/-- `sccs.cache`. -/
theorem cacheNoun_sccs (c : CacheX) : slot? 14 (Frame.cacheNoun c) = some (FinMap.toNoun FinMap.setNoun c.sccs) := by
  simp [Frame.cacheNoun, nock_exec]

/-- `rets.cache`. -/
theorem cacheNoun_rets (c : CacheX) : slot? 30 (Frame.cacheNoun c) = some (FinMap.toNoun Rets.toNoun c.rest.rets) := by
  simp [Frame.cacheNoun, nock_exec]

/-- `inl.cache`. -/
theorem cacheNoun_inl (c : CacheX) : slot? 62 (Frame.cacheNoun c) = some (FinMap.toNoun Nomm.toNoun c.rest.inl) := by
  simp [Frame.cacheNoun, nock_exec]

/-- `sccs.cache` written back as it was. -/
theorem cacheNoun_edit_sccs (c : CacheX) :
    edit? 14 (FinMap.toNoun FinMap.setNoun c.sccs) (Frame.cacheNoun c) = some (Frame.cacheNoun c) := by
  simp [Frame.cacheNoun, nock_exec]

/-- The edit of `rets.cache`. -/
theorem cacheNoun_edit_rets (c : CacheX) (J : FinMap Bell Rets) :
    edit? 30 (FinMap.toNoun Rets.toNoun J) (Frame.cacheNoun c) = some (Frame.cacheNoun (setRets c J)) := by
  simp [Frame.cacheNoun, setRets, nock_exec]

/-- **`+has:by`** on a map of the driver whose keys are bells. -/
theorem hasByB_link (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) (k : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.has.battery (C k.toNoun (C by.battery (C (FinMap.toNoun f m) layer2))))
      by.has.battery = some (Tone.zero (flag (Treap.has m k))) :=
  hasByT_link lib f m k gul tr

/-- `~(get by jets-hot)` in the gate `hot`, on the empty map: the keys are nouns. -/
theorem getHot_link (lib : Lib) (k : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C k (C by.battery
        (C (FinMap.toNoun NeedOrd.toNoun (Treap.empty : FinMap Noun NeedOrd)) layer2)))) by.get.battery
      = some (Tone.zero (unitNoun NeedOrd.toNoun (Treap.get (Treap.empty : FinMap Noun NeedOrd) k))) :=
  getByT_link lib NeedOrd.toNoun _ k gul tr

/-- **`+gas:by`** of a list of pairs on a map of the driver whose keys are bells. -/
theorem gasByB_link (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) (L : List (Bell × ν)) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.gas.battery (C (listNoun (fun p : Bell × ν => C p.1.toNoun (f p.2)) L)
      (C by.battery (C (FinMap.toNoun f m) layer2)))) by.gas.battery
      = some (Tone.zero (FinMap.toNoun f (L.foldl (fun m p => Treap.put m p.1 p.2) m))) :=
  gasByT_link lib f m L gul tr

/-- **`+gas:by`** on the empty map of forms (`*(map bell form)` is `0`). -/
theorem gasForms_link (lib : Lib) (L : List (Bell × ProdForm)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gas.battery (C (listNoun (fun p : Bell × ProdForm => C p.1.toNoun p.2.toNoun) L)
      (C by.battery (C (A 0) layer2)))) by.gas.battery
      = some (Tone.zero (FinMap.toNoun ProdForm.toNoun
          (L.foldl (fun m p => Treap.put m p.1 p.2) (Treap.empty : FinMap Bell ProdForm)))) := by
  have h := gasByB_link lib ProdForm.toNoun (Treap.empty : FinMap Bell ProdForm) L gul tr
  have e : FinMap.toNoun ProdForm.toNoun (Treap.empty : FinMap Bell ProdForm) = A 0 := FinMap.toNoun_empty _
  rw [e] at h
  exact h

/-- The noun of a cache read part by part is the noun of the cache: an edit of `sccs.cache` with what it held. -/
theorem rets_cacheNoun_eta (c : CacheX) :
    C (FinMap.toNoun Straight.toNoun c.nary) (C (FinMap.toNoun Straight.toNoun c.mono)
      (C (FinMap.toNoun FinMap.setNoun c.sccs) (C (FinMap.toNoun Rets.toNoun c.rest.rets)
        (C (FinMap.toNoun Nomm.toNoun c.rest.inl) (FinMap.toNoun NeedOrd.toNoun c.rest.sure))))) = Frame.cacheNoun c :=
  rfl

/-- **`+got:by` on `code.long-ska`** at a bell with an entry: the entry `[nomm flags]`. -/
theorem retsGotCode_link (lib : Lib) (code : FinMap Bell (Bake.VarEntry FinMap))
    (b : Bell) (e : Bake.VarEntry FinMap) (h : Treap.get code b = some e) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.got.battery (C b.toNoun (C by.battery (C (Frame.codeNoun code) layer2))))
      by.got.battery = some (Tone.zero (C e.nomm.toNoun (Frame.flagsNoun (some e.flags)))) :=
  gotByB_link lib (fun x => x) _ b _ gul tr (by
    show (code.1 b).map _ = _
    rw [show code.1 b = some e from h]
    rfl)

/-- **`+uni:in`** on two sets of bells: any set with the members of both. -/
theorem uniInS_link (lib : Lib) (a b u : FinMap Bell Unit) (gul : Noun) (tr : Trace)
    (hu : ∀ k, Treap.has u k = (Treap.has a k || Treap.has b k)) :
    minkR lib gul tr (C in.uni.battery (C (FinMap.setNoun b) (C in.battery (C (FinMap.setNoun a) layer2))))
      in.uni.battery = some (Tone.zero (FinMap.setNoun u)) :=
  uniInT_link lib a b u gul tr hu

/-- **The bunt of `bell`** in the sample of a gate that an arm of `ride` builds: the context `y` of the mold is slot
31 of the arm's context, its own two arms are at 118 and 119 of that. -/
theorem bellBunt_ctx (lib : Lib) {ctx y : Noun} (hy : slot? 31 ctx = some y) (h11 : slot? 2039 ctx = some sockArm)
    (h10 : slot? 2038 ctx = some capeArm) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ident_mold.battery (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) y)) ident_mold.battery
      = some (Tone.zero (C (C (A 1) (A 0)) (C (A 0) (A 0)))) := by
  have e11 : slot? 119 y = some sockArm := (slot_part hy rfl rfl rfl).trans h11
  have e10 : slot? 118 y = some capeArm := (slot_part hy rfl rfl rfl).trans h10
  rcases y with _ | ⟨a, _ | ⟨b, z⟩⟩ <;> (try (simp [nock_exec] at e11; done))
  rw [bellMold_eq]
  exact minkR_of_nock lib gul tr (bell_bunt_nock (z := z) (by simp [nock_exec]) (by simpa [nock_exec] using e10)
    (by simpa [nock_exec] using e11))

end Link
end Formalization
