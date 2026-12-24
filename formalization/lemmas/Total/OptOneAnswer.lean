import lemmas.Total.OptWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The fuelled `+optimize` has one answer (track TOT, run eighteen, 1 c)

`optArm Ps` (`PokeFuel.lean`) is `Opt.optimizeF` at SOME pair of fuels at which it returns: until here nothing
said that two pairs of fuels give one answer, so the arm of the instance was "an answer of some fuel".  Here:

* **`optimizeH_mono`**: `optimizeH` (the driver at the Hoon's passes) is monotone in its two fuels: what it
  returns at `(F, sf)` it returns at every `(F', sf')` with `F ≤ F'`, `sf ≤ sf'`.  No invariant is taken: every
  fuelled recursion of the driver and of `+switch-chains` answers `none` when its fuel ends;
* **`optArmH_eq`**: where `optimizeH F sf s = some r` at any fuels, `optArm passesH s = some r`.  So the arm of the
  instance is the function the rows execute (`optimizeH 100000 100000`) wherever that one returns;
* **`optArmH_ok`**: on a straight with the input invariant, one answer `s'`: `optArm passesH s = some s'`, and
  `optimizeH F' sf' s = some s'` past a bound of the two fuels.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt

open Nock

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- What `x` answers, `y` answers. -/
def OLe {α : Type} (x y : Option α) : Prop := ∀ r, x = some r → y = some r

theorem OLe.rfl {α : Type} {x : Option α} : OLe x x := fun _ h => h

theorem OLe.bind {α β : Type} {x x' : Option α} {f f' : α → Option β} (h : OLe x x')
    (hf : ∀ a, OLe (f a) (f' a)) : OLe (x.bind f) (x'.bind f') := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.1 hr
  rw [h a ha, Option.bind_some]
  exact hf a r hr

theorem OLe.map {α β : Type} {x x' : Option α} (g : α → β) (h : OLe x x') : OLe (x.map g) (x'.map g) := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := Option.map_eq_some_iff.1 hr
  rw [h a ha, Option.map_some, hr]

theorem OLe.ite {α : Type} {c : Prop} [Decidable c] {a a' b b' : Option α} (ha : c → OLe a a')
    (hb : ¬ c → OLe b b') : OLe (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc, if_true]; exact ha hc
  · simp only [hc, if_false]; exact hb hc

theorem OLe.of_mono {α : Type} {f : Nat → Option α} (h : FuelMono f) {n m : Nat} (hn : n ≤ m) : OLe (f n) (f m) :=
  fun r hr => h n m r hn hr

section
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-! ## `+switch-chains` -/

theorem chainOf_le (bl : Map Blob) (rev : Map (List Nat)) : ∀ (n m p : Nat), n ≤ m →
    OLe (Opt.chainOf bl rev n p) (Opt.chainOf bl rev m p)
  | 0, _, _, _ => fun r h => by simp [Opt.chainOf] at h
  | n + 1, 0, _, hn => by omega
  | n + 1, m + 1, p, hn => by
    simp only [Opt.chainOf]
    refine OLe.bind OLe.rfl fun t => ?_
    cases t with
    | none => exact OLe.rfl
    | some t =>
      refine OLe.map _ (OLe.bind OLe.rfl fun nb => OLe.ite (fun _ => OLe.rfl) fun _ => ?_)
      refine OLe.ite (fun _ => OLe.rfl) fun _ => OLe.bind OLe.rfl fun t2 => ?_
      cases t2 with
      | none => exact OLe.rfl
      | some t2 => exact OLe.ite (fun _ => OLe.rfl) fun _ => chainOf_le bl rev n m t.miss (by omega)

theorem plainsOf_le (bl : Map Blob) (rev : Map (List Nat)) : ∀ (n m p : Nat), n ≤ m →
    OLe (Opt.plainsOf bl rev n p) (Opt.plainsOf bl rev m p)
  | 0, _, _, _ => fun r h => by simp [Opt.plainsOf] at h
  | n + 1, 0, _, hn => by omega
  | n + 1, m + 1, p, hn => by
    simp only [Opt.plainsOf]
    refine OLe.bind OLe.rfl fun t => ?_
    cases t with
    | none => exact OLe.rfl
    | some t =>
      refine OLe.map _ (OLe.bind OLe.rfl fun nb => OLe.ite (fun _ => OLe.rfl) fun _ => ?_)
      split
      · refine OLe.ite (fun _ => OLe.rfl) fun _ => OLe.bind OLe.rfl fun t2 => ?_
        cases t2 with
        | none => exact OLe.rfl
        | some t2 => exact OLe.ite (fun _ => OLe.rfl) fun _ => plainsOf_le bl rev n m t.miss (by omega)
      · exact OLe.rfl

omit [Opt.MapKeys Map] in
theorem stree_le (d mis : Nat) : ∀ (n m : Nat) (cas : List Opt.SCase) (ids : List Nat) (out : Map Blob), n ≤ m →
    OLe (Opt.stree d mis n cas ids out) (Opt.stree d mis m cas ids out)
  | 0, _, _, _, _, _ => fun r h => by simp [Opt.stree] at h
  | n + 1, 0, _, _, _, hn => by omega
  | n + 1, m + 1, [], _, _, _ => by simp only [Opt.stree]; exact OLe.rfl
  | n + 1, m + 1, [x], _, _, _ => by simp only [Opt.stree]; exact OLe.rfl
  | n + 1, m + 1, a :: b :: t, ids, out, hn => by
    simp only [Opt.stree]
    split
    · refine OLe.bind (stree_le d mis n m _ _ _ (by omega)) fun x => ?_
      exact OLe.map _ (stree_le d mis n m _ _ _ (by omega))
    · exact OLe.rfl

theorem switchTag_le (bl out : Map Blob) (o : Nat) (cs : List Opt.STest) (done : List Nat) {n m : Nat}
    (hn : n ≤ m) : OLe (Opt.switchTag bl out n o cs done) (Opt.switchTag bl out m o cs done) := by
  cases cs with
  | nil => simp only [Opt.switchTag]; exact OLe.rfl
  | cons t0 tl =>
    simp only [Opt.switchTag]
    exact OLe.bind OLe.rfl fun cas => OLe.bind (stree_le _ _ n m _ _ _ hn) fun _ => OLe.rfl

theorem switchPlain_le (bl out : Map Blob) (o : Nat) (ps : List (Nat × Opt.SPlain)) (done : List Nat) (nex : Nat)
    {n m : Nat} (hn : n ≤ m) :
    OLe (Opt.switchPlain bl out n o ps done nex) (Opt.switchPlain bl out m o ps done nex) := by
  cases ps with
  | nil => simp only [Opt.switchPlain]; exact OLe.rfl
  | cons p0 pl =>
    simp only [Opt.switchPlain]
    exact OLe.bind OLe.rfl fun cas => OLe.bind (stree_le _ _ n m _ _ _ hn) fun _ => OLe.rfl

theorem switchWalk_le (bl : Map Blob) (rev : Map (List Nat)) {n m : Nat} (hn : n ≤ m) :
    ∀ (topo : List Nat) (out : Map Blob) (done : List Nat) (nex : Nat),
      OLe (Opt.switchWalk bl rev n topo out done nex) (Opt.switchWalk bl rev m topo out done nex)
  | [], _, _, _ => by simp only [Opt.switchWalk]; exact OLe.rfl
  | o :: rest, out, done, nex => by
    simp only [Opt.switchWalk]
    refine OLe.ite (fun _ => switchWalk_le bl rev hn rest _ _ _) fun _ => ?_
    refine OLe.bind (chainOf_le bl rev n m o hn) fun cs => OLe.ite (fun _ => ?_) fun _ => ?_
    · exact OLe.bind (switchTag_le bl out o cs done hn) fun x => switchWalk_le bl rev hn rest _ _ _
    · refine OLe.bind (plainsOf_le bl rev n m o hn) fun ps => OLe.ite (fun _ => switchWalk_le bl rev hn rest _ _ _)
        fun _ => ?_
      exact OLe.bind (switchPlain_le bl out o ps done nex hn) fun x => switchWalk_le bl rev hn rest _ _ _

/-- **`+switch-chains` is monotone in its fuel.** -/
theorem switchChains_le (bl : Map Blob) {n m : Nat} (hn : n ≤ m) :
    OLe (Opt.switchChains n bl) (Opt.switchChains m bl) := by
  simp only [Opt.switchChains]
  exact OLe.bind (OLe.of_mono (bbTopo_mono bl) hn) fun topo => switchWalk_le bl _ hn topo _ _ _

/-! ## The driver -/

theorem structLoop_le {f f' : Nat} (hf : f ≤ f') : ∀ (n n' : Nat) (bl : Map Blob) (topo : List Nat)
    (rev : Map (List Nat)), n ≤ n' → OLe (Opt.structLoop f n bl topo rev) (Opt.structLoop f' n' bl topo rev)
  | 0, _, _, _, _, _ => fun r h => by simp [Opt.structLoop] at h
  | n + 1, 0, _, _, _, hn => by omega
  | n + 1, n' + 1, bl, topo, rev, hn => by
    simp only [Opt.structLoop]
    refine OLe.bind (OLe.of_mono (removeHops_mono bl rev topo) hf) fun r1 => OLe.bind OLe.rfl fun r2 => ?_
    refine OLe.bind (OLe.of_mono (removeEmptyMiddle_mono r2.2) hf) fun r3 => OLe.ite (fun _ => OLe.rfl) fun _ => ?_
    exact OLe.bind (OLe.of_mono (bbTopo_mono r3.2) hf) fun topo' => structLoop_le hf n n' _ _ _ (by omega)

theorem optimizeOnce_le (P : Opt.Passes Map) (s : Straight Map) {f f' : Nat} (hf : f ≤ f') :
    OLe (Opt.optimizeOnce f P s) (Opt.optimizeOnce f' P s) := by
  simp only [Opt.optimizeOnce]
  refine OLe.bind (OLe.of_mono (bbTopo_mono s.blocks) hf) fun topo0 => ?_
  refine OLe.bind (structLoop_le hf f f' _ _ _ hf) fun r => OLe.bind OLe.rfl fun ra => ?_
  refine OLe.bind OLe.rfl fun bt => OLe.bind OLe.rfl fun bd => ?_
  refine OLe.bind (OLe.of_mono (removeHops_mono _ _ _) hf) fun r1 => OLe.bind OLe.rfl fun r2 => ?_
  exact OLe.map _ (OLe.of_mono (removeEmptyMiddle_mono r2.2) hf)

theorem optLoop_le (P : Opt.Passes Map) {f f' : Nat} (hf : f ≤ f') : ∀ (n n' : Nat) (s : Straight Map), n ≤ n' →
    OLe (Opt.optLoop f P n s) (Opt.optLoop f' P n' s)
  | 0, _, _, _ => fun r h => by simp [Opt.optLoop] at h
  | n + 1, 0, _, hn => by omega
  | n + 1, n' + 1, s, hn => by
    simp only [Opt.optLoop]
    exact OLe.bind (optimizeOnce_le P s hf) fun r => OLe.ite (fun _ => optLoop_le P hf n n' _ (by omega))
      fun _ => OLe.rfl

/-- The loop of `+optimize` reads `alias` and `trim` of the passes only. -/
theorem optLoop_congr {P P' : Opt.Passes Map} (ha : P.alias = P'.alias) (ht : P.trim = P'.trim) (f : Nat) :
    ∀ (n : Nat) (s : Straight Map), Opt.optLoop f P n s = Opt.optLoop f P' n s
  | 0, _ => rfl
  | n + 1, s => by
    have e : Opt.optimizeOnce f P s = Opt.optimizeOnce f P' s := by
      simp only [Opt.optimizeOnce, ha, ht]
    simp only [Opt.optLoop, e]
    cases Opt.optimizeOnce f P' s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      split
      · exact optLoop_congr ha ht f n r.2
      · rfl

/-- **`+optimize` is monotone in the fuel of the driver and in the answers of its `switch`.** -/
theorem optimizeF_le {P P' : Opt.Passes Map} (ha : P.alias = P'.alias) (ht : P.trim = P'.trim)
    (hs : ∀ bl, OLe (P.switch bl) (P'.switch bl)) (s : Straight Map) {f f' : Nat} (hf : f ≤ f') :
    OLe (Opt.optimizeF f P s) (Opt.optimizeF f' P' s) := by
  simp only [Opt.optimizeF]
  rw [← optLoop_congr ha ht f' f' s]
  exact OLe.bind (optLoop_le P hf f f' s hf) fun s' => OLe.map _ (hs _)

end

end TotOpt

namespace Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.TotOpt

/-- **`optimizeH` is monotone in its two fuels**: what it returns at `(F, sf)` it returns at every larger pair. -/
theorem optimizeH_mono {F F' sf sf' : Nat} (hF : F ≤ F') (hs : sf ≤ sf') (s : Straight TM) {r : Straight TM}
    (h : optimizeH F sf s = some r) : optimizeH F' sf' s = some r :=
  optimizeF_le (P := passesH sf) (P' := passesH sf') rfl rfl (fun bl => switchChains_le bl hs) s hF r h

/-- **The arm of the instance is the executed function**: where `optimizeH` returns at some fuels, `optArm passesH`
returns the same. -/
theorem optArmH_eq {F sf : Nat} {s r : Straight TM} (h : optimizeH F sf s = some r) : optArm passesH s = some r := by
  have hex : ∃ k : Nat × Nat, (Opt.optimizeF k.2 (passesH k.1) s).isSome := ⟨(sf, F), by
    show (optimizeH F sf s).isSome = true
    rw [h]; rfl⟩
  unfold optArm
  rw [dif_pos hex]
  obtain ⟨r0, h0⟩ := Option.isSome_iff_exists.mp hex.choose_spec
  have h0' : optimizeH hex.choose.2 hex.choose.1 s = some r0 := h0
  have a := optimizeH_mono (Nat.le_max_left hex.choose.2 F) (Nat.le_max_left hex.choose.1 sf) s h0'
  have b := optimizeH_mono (Nat.le_max_right hex.choose.2 F) (Nat.le_max_right hex.choose.1 sf) s h
  rw [h0, Option.some.inj (a.symm.trans b)]

/-- **One answer on a straight with the input invariant**: the arm of the instance returns it, and so does
`optimizeH` past a bound of the two fuels. -/
theorem optArmH_ok {s : Straight TM} (h : OptOK s) :
    ∃ F sf s', optArm passesH s = some s' ∧ ∀ F' sf', F ≤ F' → sf ≤ sf' → optimizeH F' sf' s = some s' := by
  obtain ⟨ρ, L, hI, hJ, hR, -⟩ := h
  obtain ⟨F, s', hF⟩ := optimizeH_ret hI hJ hR
  exact ⟨F, sfuelOf ρ L, s', optArmH_eq (hF F (Nat.le_refl _)),
    fun F' sf' h1 h2 => optimizeH_mono h1 h2 s (hF F (Nat.le_refl _))⟩

end Total
end SkaModel
end Formalization
