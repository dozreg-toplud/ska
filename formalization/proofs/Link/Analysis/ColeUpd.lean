import proofs.Link.Analysis.Cole
import proofs.Link.Analysis.Ana
import proofs.Link.Analysis.BellGraph
import proofs.Link.Library.Rep
import proofs.Link.Restated.Jets

/-!
# `+ska-cole-update` (Hoon 1409) and `+ska-cole-restore` (Hoon 1448) on typed registrations

The arms fold `+cole-match` and `+cole-put` over a set of bells.  The model `Total.coleUpdate` folds the same over a
LIST of bells with their capes, on registrations that are nouns, and keeps `call.cole` only, a map of bells to
`Ring`.  Here the fold is stated on what the Nock is given: typed maps `seek`, `core`, `arms`, sets `bells`, `hot`,
and the pair `[call back]` (`ColeM`) with the rings as nouns.  `coleStepR_call`, `coleFold_call` and
`coleRestoreR_call` say that `call` of the product is the map of the nouns of the model's rings (`mapV Ring.toNoun`),
where the keys of `core` are nouns of paths (`Total.PathKeys`); `pathKeys_core`: they are, at the noun of typed
registrations.

* **`coleStepR`**: the gate `|=([b=bell c=_cole] ..)`: `none` where the bell has no entry in `seek` (`+got:by`
  crashes, `%ska-seek`) or `+cole-match` crashes;  **`coleUpdR`**: the fold over `~(rep in bells)`;
* **`keySetT`**, `keyByT_link`: `~(key by m)` of a map of the driver;
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana SkaModel.Bake Compiler Hoon SkaModel.Total Pill

/-- `[call back]`. -/
noncomputable def coleMN (c : ColeM Bell Noun) : Noun :=
  C (Treap.toNoun id c.call) (Treap.toNoun Treap.setNoun c.back)

/-- The gate of `+ska-cole-update` (Hoon 1415 to 1422). -/
noncomputable def coleStepR (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) (b : Bell) (c : ColeM Bell Noun) : Option (ColeM Bell Noun) :=
  (Treap.get seek b).bind fun sek =>
    (coleMatchR b sek core arms hot).map fun r =>
      match r with
      | none => c
      | some rg => colePutM b rg c

/-- **`+ska-cole-update`**, the new `cole.jets.lon`. -/
noncomputable def coleUpdR (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) (bells : FinMap Bell Unit) (c : ColeM Bell Noun) : Option (ColeM Bell Noun) :=
  (Treap.rap bells).foldlM (fun s p => coleStepR seek core arms hot p.1 s) c

/-! ## `+key:by` on a map of the driver -/

section keys

variable {κ ν : Type} [DecidableEq κ] [TKey κ]

/-- A map with other values. -/
def mapV {ν' : Type} (g : ν → ν') (m : FinMap κ ν) : FinMap κ ν' :=
  ⟨fun k => (m.1 k).map g, by
    obtain ⟨l, hl⟩ := m.2
    exact ⟨l, fun k h => hl k (fun e => h (by simp [e]))⟩⟩

/-- The keys of a map, a set of the driver. -/
def keySetT (m : FinMap κ ν) : FinMap κ Unit := mapV (fun _ => ()) m

omit [DecidableEq κ] in
theorem mapV_toNoun {ν' : Type} (g : ν → ν') (f : ν' → Noun) (m : FinMap κ ν) :
    FinMap.toNoun f (mapV g m) = FinMap.toNoun (fun v => f (g v)) m := by
  refine isMap_ext (FinMap.isMap_toNoun _ _) (FinMap.isMap_toNoun _ _) fun kn vn => ?_
  rw [FinMap.get_toNoun, FinMap.get_toNoun]
  constructor
  · rintro ⟨k, v, h, rfl, rfl⟩
    have h' : (m.1 k).map g = some v := h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨k, w, hw, rfl, rfl⟩
  · rintro ⟨k, v, h, rfl, rfl⟩
    exact ⟨k, g v, by show (m.1 k).map g = _; rw [h]; rfl, rfl, rfl⟩

omit [DecidableEq κ] in
/-- The set of the keys lists them in the order of the map. -/
theorem keySetT_rap (m : FinMap κ ν) : (FinMap.rap (keySetT m)).map Prod.fst = (FinMap.rap m).map Prod.fst := by
  unfold FinMap.rap
  have e : FinMap.toNoun (fun _ => A 0) (keySetT m) = FinMap.toNoun (fun _ => A 0) m := mapV_toNoun _ _ m
  rw [e]
  generalize preorder (FinMap.toNoun (fun _ => A 0) m) = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 : ((keySetT m).entry x).map Prod.fst = (m.entry x).map Prod.fst := by
      rcases x with a | ⟨k, v⟩
      · rfl
      · simp only [FinMap.entry, keySetT, mapV]
        cases FinMap.decode? (κ := κ) k with
        | none => rfl
        | some k' => cases h : m.1 k' <;> simp [h]
    cases h2 : m.entry x <;> cases h3 : (keySetT m).entry x <;> simp_all [List.filterMap_cons]

/-- `+put:by` under a map over the values. -/
theorem mapV_put {ν' : Type} (g : ν → ν') (m : FinMap κ ν) (k : κ) (v : ν) :
    mapV g (Treap.put m k v) = Treap.put (mapV g m) k (g v) := by
  apply Subtype.ext
  funext x
  show (if x = k then some v else m.1 x).map g = if x = k then some (g v) else (m.1 x).map g
  split <;> rfl

theorem keySetT_has (m : FinMap κ ν) (k : κ) : Treap.has (keySetT m) k = (Treap.get m k).isSome := by
  show ((m.1 k).map fun _ => ()).isSome = (m.1 k).isSome
  cases m.1 k <;> rfl

/-- **`+key:by`** on a map of the driver. -/
theorem keyByT_link (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.battery (C (Treap.toNoun f m) layer2)) by.key.arm
      = some (Tone.zero (Treap.setNoun (keySetT m))) := by
  obtain ⟨out, he, hs, hh⟩ := key_by (mug := mugF) layer2 ⟨in.arm_at, gorIn_morIn_layer2⟩
    (Treap.toNoun f m) (FinMap.isMap_toNoun f m)
  have e : out = Treap.setNoun (keySetT m) := by
    refine fs_eq _ hs fun kn => ?_
    rw [hh]
    constructor
    · rintro ⟨v, hg⟩
      obtain ⟨k, w, hx, rfl, rfl⟩ := (FinMap.get_toNoun f m _ _).1 hg
      refine ⟨k, ?_, rfl⟩
      rw [keySetT_has]
      show (m.1 k).isSome = true
      rw [hx]; rfl
    · rintro ⟨k, hk, rfl⟩
      rw [keySetT_has] at hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
      exact ⟨f v, (FinMap.get_toNoun f m _ _).2 ⟨k, v, hv, rfl, rfl⟩⟩
  subst e
  exact minkR_of_nock lib gul tr (nock_of_eval he)

end keys

/-- `+got:by` on a map keyed by bells, the key as the run shows it. -/
theorem gotBy_bell (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Bell ν) (b : Bell) (v : ν) (gul : Noun) (tr : Trace)
    (h : Treap.get m b = some v) :
    minkR lib gul tr (C by.got.battery (C b.toNoun (C by.battery (C (Treap.toNoun f m) layer2)))) by.got.battery
      = some (Tone.zero (f v)) := gotByT_link lib f m b v gul tr h

/-! ## The product and the model -/

/-- **The keys of the noun of `core` are nouns of paths**: the registrations are typed, a key of `core` is a `Pax`. -/
theorem pathKeys_core (r : Regs) : PathKeys (XN.core r) :=
  pathKeys_of_lists fun p _ hg => by
    obtain ⟨x, rfl⟩ := XN_core_keys r hg
    exact ⟨x.toList, rfl⟩

/-- `+ska-cole-restore`: the fold from the empty maps over the bells of the code table. -/
noncomputable def coleRestoreR {ν : Type} (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit) (code : FinMap Bell ν) : Option (ColeM Bell Noun) :=
  coleUpdR seek core arms hot (keySetT code) ⟨Treap.empty, Treap.empty⟩

theorem coleMN_empty : coleMN ⟨Treap.empty, Treap.empty⟩ = C (A 0) (A 0) := by
  unfold coleMN
  rw [show Treap.toNoun id (Treap.empty : FinMap Bell Noun) = A 0 from fm_empty id,
    show Treap.toNoun Treap.setNoun (Treap.empty : FinMap Noun (FinMap Bell Unit)) = A 0 from fm_empty _]

theorem coleStepR_call {seek : FinMap Bell Cape} {b : Bell} {sek : Cape} (h : Treap.get seek b = some sek)
    (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit)
    (hpaths : PathKeys (Treap.toNoun Treap.setNoun core)) (c : ColeM Bell Noun) (cm : FinMap Bell Ring)
    (hc : c.call = mapV Ring.toNoun cm) :
    (coleStepR seek core arms hot b c).map ColeM.call =
      (coleStep (Treap.toNoun Treap.setNoun core) (Treap.toNoun Treap.setNoun arms)
        (fun p a => Treap.has hot (C p (A a))) cm (b, sek)).map (mapV Ring.toNoun) := by
  unfold coleStepR coleStep
  rw [h]
  simp only [Option.bind_some, coleMatchR_eq b sek core arms hot hpaths, Option.map_map]
  congr 1
  funext r
  cases r with
  | none => exact hc
  | some rg =>
    show (colePutM b rg.toNoun c).call = mapV Ring.toNoun (Treap.put cm b rg)
    rw [mapV_put, ← hc]
    rfl

/-- **`call` of the product is the model's `coleUpdate`** over any list of bells that have a cape. -/
theorem coleFold_call {seek : FinMap Bell Cape} (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) (hpaths : PathKeys (Treap.toNoun Treap.setNoun core)) :
    ∀ (L : List (Bell × Cape)) (c : ColeM Bell Noun) (cm : FinMap Bell Ring), c.call = mapV Ring.toNoun cm →
    (∀ p ∈ L, Treap.get seek p.1 = some p.2) →
    ((L.map Prod.fst).foldlM (fun s b => coleStepR seek core arms hot b s) c).map ColeM.call =
      (coleUpdate (Treap.toNoun Treap.setNoun core) (Treap.toNoun Treap.setNoun arms)
        (fun p a => Treap.has hot (C p (A a))) L cm).map (mapV Ring.toNoun)
  | [], c, cm, hc, _ => congrArg some hc
  | (b, sek) :: L, c, cm, hc, h => by
    have h1 := coleStepR_call (h (b, sek) (by simp)) core arms hot hpaths c cm hc
    simp only [List.map_cons, List.foldlM_cons, coleUpdate, bind]
    generalize coleStep _ _ _ cm (b, sek) = o at h1 ⊢
    cases hs : coleStepR seek core arms hot b c with
    | none =>
      rw [hs] at h1
      cases o with
      | none => rfl
      | some _ => cases h1
    | some c' =>
      rw [hs] at h1
      cases o with
      | none => cases h1
      | some cm' =>
        simp only [Option.bind_some]
        exact coleFold_call core arms hot hpaths L c' cm' (Option.some.inj h1) fun q hq => h q (by simp [hq])

theorem coleUpdR_list (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) (bells : FinMap Bell Unit) (c : ColeM Bell Noun) :
    coleUpdR seek core arms hot bells c =
      ((Treap.rap bells).map Prod.fst).foldlM (fun s b => coleStepR seek core arms hot b s) c := by
  unfold coleUpdR
  rw [List.foldlM_map]

/-- **`+ska-cole-restore` is the model's `coleRestore`** (its `call`), the capes `seek` of the table's own entries. -/
theorem coleRestoreR_call (code : FinMap Bell (VarEntry FinMap)) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit)
    (hpaths : PathKeys (Treap.toNoun Treap.setNoun core)) :
    (coleRestoreR (mapV (fun e => e.seek) code) core arms hot code).map ColeM.call =
      (coleRestore (Treap.toNoun Treap.setNoun core) (Treap.toNoun Treap.setNoun arms)
        (fun p a => Treap.has hot (C p (A a))) code).map (mapV Ring.toNoun) := by
  unfold coleRestoreR coleRestore
  rw [coleUpdR_list]
  have e : (Treap.rap (keySetT code)).map Prod.fst = (allSeeks code).map Prod.fst := by
    show (FinMap.rap (keySetT code)).map Prod.fst = _
    rw [keySetT_rap]
    unfold allSeeks
    rw [List.map_map]
    rfl
  rw [e]
  refine coleFold_call core arms hot hpaths (allSeeks code) _ Treap.empty (Subtype.ext rfl) fun p hp => ?_
  unfold allSeeks at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hg := (Treap.mem_rap code q.1 q.2).mp hq
  show (code.1 q.1).map _ = _
  have hg' : code.1 q.1 = some q.2 := hg
  rw [hg']; rfl

end Link
end Formalization
