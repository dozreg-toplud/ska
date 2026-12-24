import lemmas.Link.State.Bridge
import lemmas.Link.Lib.MapOps
import lemmas.Link.Mold.Bell
import lemmas.Link.Mold.Nomm
import lemmas.Link.Mold.Lazy
import lemmas.Link.Mold.Soft
import lemmas.Link.ModelAux
import lemmas.Run.Model.Ska.SoundFar
import lemmas.Run.Model.Ska.RunShape
import lemmas.Run.Model.Ska.ToStraight

/-!
# The mold `code.long-ska`, `(map bell [=nomm pure=? total=?])` (helper k3)

`+hinted` and `+sound-far` take the code table of the driver whole; their models take the read they make of it:
`hinted` the flag `pure` of a bell, `soundFar` its nomm, `none` where `+got:by` crashes.  The type here is one map,
`CodeTab`, with the two reads `CodeTab.pure`, `CodeTab.nomm`; `codeNoun_tab` says that the code table of the state
bridge (`Frame.codeNoun`) is the noun of such a map.  `gotCode_l2` is `+got:by` on it.
-/

namespace Formalization
namespace Link

open Nock Pill SkaModel SkaModel.Comp SkaModel.Ana SkaModel.Bake Compiler Hoon

abbrev CodeTab : Type := FinMap Bell (Nomm × Bool × Bool)

/-- `[=nomm pure=? total=?]`. -/
def codeEntNoun (e : Nomm × Bool × Bool) : Noun := C e.1.toNoun (C (flag e.2.1) (flag e.2.2))
theorem codeEntNoun_mk (n : Nomm) (p t : Bool) : codeEntNoun (n, p, t) = C n.toNoun (C (flag p) (flag t)) := rfl

noncomputable def codeTabNoun (c : CodeTab) : Noun := FinMap.toNoun codeEntNoun c

/-- `pure:(~(got by cod) b)`. -/
noncomputable def CodeTab.pure (c : CodeTab) (b : Bell) : Option Bool := (Treap.get c b).map fun e => e.2.1

/-- `nomm:(~(got by cod) b)`. -/
noncomputable def CodeTab.nomm (c : CodeTab) (b : Bell) : Option Nomm := (Treap.get c b).map Prod.fst

/-- The table that the state bridge's `code` and `flags` make. -/
noncomputable def codeTabOf (fl : FinMap Bell (Bool × Bool)) (code : FinMap Bell (VarEntry FinMap)) : CodeTab :=
  Frame.mapK (fun b e => (e.nomm, (fl.1 b).getD (false, false))) code

/-! ## The hint tags of `+hinted` (track PS)

`?=(hint-static p.nomm)` and `?=(hint-dynamic p.p.nomm)` are chains of tests `=(tag c)` in the Nock; the loop of the
script took them one test a round.  With the model's flag opened once, in the form of the Nock's tests (the
constant on the left), the chain falls in one step: where the flag is yes the tag is one of the constants (the
cases, then `subst`), where it is no every test is no. -/

theorem hintStatic_true_iff (t : Nat) : hintStatic t = true ↔ (t = 1953853282 ∨ t = 2036429432) := by
  unfold hintStatic HintTag.bout HintTag.xray
  constructor <;> intro h
  · simp at h; omega
  · simp; omega

theorem hintStatic_false_iff (t : Nat) : hintStatic t = false ↔ (¬ 1953853282 = t ∧ ¬ 2036429432 = t) := by
  unfold hintStatic HintTag.bout HintTag.xray
  constructor <;> intro h
  · simp at h; omega
  · simp; omega

theorem hintDynamic_true_iff (t : Nat) : hintDynamic t = true ↔
    (t = 1953853282 ∨ t = 2036429432 ∨ t = 1852403827 ∨ t = 2020501866 ∨ t = 1702259052 ∨ t = 1802401128 ∨
      t = 1684955496 ∨ t = 1702063980 ∨ t = 1851876717 ∨ t = 1953460339 ∨ t = 1735355507) := by
  unfold hintDynamic HintTag.bout HintTag.xray HintTag.spin HintTag.jinx HintTag.live HintTag.slog Tag.hunk Tag.hand Tag.lose Tag.mean Tag.spot
  constructor <;> intro h
  · simp at h; omega
  · simp; omega

theorem hintDynamic_false_iff (t : Nat) : hintDynamic t = false ↔
    (¬ 1953853282 = t ∧ ¬ 2036429432 = t ∧ ¬ 1852403827 = t ∧ ¬ 2020501866 = t ∧ ¬ 1702259052 = t ∧ ¬ 1802401128 = t ∧
      ¬ 1684955496 = t ∧ ¬ 1702063980 = t ∧ ¬ 1851876717 = t ∧ ¬ 1953460339 = t ∧ ¬ 1735355507 = t) := by
  unfold hintDynamic HintTag.bout HintTag.xray HintTag.spin HintTag.jinx HintTag.live HintTag.slog Tag.hunk Tag.hand Tag.lose Tag.mean Tag.spot
  constructor <;> intro h
  · simp at h; omega
  · simp; omega
/-- **`+got:by`** on the code table (the encoders written out, in the form a run meets them). -/
theorem gotCode_l2 (lib : Lib) (c : CodeTab) (b : Bell) (e : Nomm × Bool × Bool) (h : Treap.get c b = some e)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.got.battery (C b.toNoun (C by.battery (C (codeTabNoun c) layer2)))) by.got.battery
      = some (Tone.zero (codeEntNoun e)) :=
  gotByT_l2 lib codeEntNoun c b e gul tr h

/-- Two maps whose values have the same nouns have the same noun. -/
theorem finMap_noun_ext {κ ν ν' : Type} [TKey κ] (f : ν → Noun) (f' : ν' → Noun) (m : FinMap κ ν) (m' : FinMap κ ν')
    (h : ∀ k, (m.1 k).map f = (m'.1 k).map f') : FinMap.toNoun f m = FinMap.toNoun f' m' := by
  refine isMap_ext (FinMap.isMap_toNoun f m) (FinMap.isMap_toNoun f' m') fun kn vn => ?_
  rw [FinMap.get_toNoun, FinMap.get_toNoun]
  constructor
  · rintro ⟨k, v, h1, h2, h3⟩
    have := h k
    rw [h1] at this
    obtain ⟨v', h4, h5⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨k, v', h4, h2, h3.trans h5.symm⟩
  · rintro ⟨k, v, h1, h2, h3⟩
    have := h k
    rw [h1] at this
    obtain ⟨v', h4, h5⟩ := Option.map_eq_some_iff.mp this
    exact ⟨k, v', h4, h2, h3.trans h5.symm⟩

/-- The code table of the state bridge is the noun of a `CodeTab` (a bell with no flags reads `[| |]`). -/
theorem codeNoun_tab (fl : FinMap Bell (Bool × Bool)) (code : FinMap Bell (VarEntry FinMap)) :
    Frame.codeNoun fl code = codeTabNoun (codeTabOf fl code) := by
  refine finMap_noun_ext _ _ _ _ fun k => ?_
  simp only [codeTabOf, Frame.mapK, Option.map_map]
  congr 1
  funext e
  cases h : fl.1 k <;> simp [codeEntNoun, Frame.flagsNoun, h]

/-! ## `+sound-far` in the Hoon's recursion -/

/-- `?=(?(%none %this %lax) -.ned)`. -/
def sfQuiet : NeedOrd → Bool
  | NeedOrd.none => true
  | NeedOrd.this => true
  | NeedOrd.lax _ _ => true
  | _ => false

/-- `+sound-far` by one recursion on the depth and the nomm (the Hoon's `$(nom .., dep ..)`); the model `soundFar`
is a recursion on the depth around one on the nomm. -/
def soundFarH (cod : Bell → Option Nomm) (dep : Nat) (nom : Nomm) (ned : NeedOrd) : Option Bool :=
  if sfQuiet ned then some true else
  match nom with
  | Nomm.cons p q => andB (soundFarH cod dep p (ordHalves ned).1) (soundFarH cod dep q (ordHalves ned).2)
  | Nomm.n0 a => some (decide (0 = a))
  | Nomm.n6 _ q r => andB (soundFarH cod dep q ned) (soundFarH cod dep r ned)
  | Nomm.n7 _ q => soundFarH cod dep q ned
  | Nomm.n11s _ q _ => soundFarH cod dep q ned
  | Nomm.n11d _ _ q _ => soundFarH cod dep q ned
  | Nomm.mean _ _ q _ _ => soundFarH cod dep q ned
  | Nomm.n2 _ _ Option.none => some false
  | Nomm.n2 _ _ (some (b, _)) =>
      if h : dep = 0 then some false else (cod b).bind fun m => soundFarH cod (dep - 1) m ned
  | Nomm.n10 a v q =>
      (needOrdEdit a ned).bind fun e => andB (soundFarH cod dep v e.1) (soundFarH cod dep q e.2)
  | _ => some false
termination_by (dep, sizeOf nom)
decreasing_by all_goals simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega) | omega

theorem andO_andB (x y : Option Bool) : andO x y = andB x y := by
  rcases x with _ | _ | _ <;> rfl

/-- One depth, by the nomm. -/
theorem sfAt_eq (cod : Bell → Option Nomm) (dep : Nat) (rec : Nomm → NeedOrd → Option Bool)
    (hr : dep ≠ 0 → ∀ m ned, rec m ned = soundFarH cod (dep - 1) m ned) :
    ∀ (nom : Nomm) (ned : NeedOrd), sfAt cod dep rec nom ned = soundFarH cod dep nom ned := by
  intro nom
  induction nom with
  | n2 p q info ihp ihq =>
    intro ned
    rw [soundFarH.eq_def]
    rcases info with _ | ⟨b, k⟩
    · cases ned <;> simp [sfAt, sfQuiet]
    · by_cases hd : dep = 0
      · cases ned <;> simp [sfAt, sfQuiet, hd]
      · cases ned <;> simp [sfAt, sfQuiet, hd, hr hd]
  | _ => intro ned; rw [soundFarH.eq_def]; cases ned <;> simp_all [sfAt, sfQuiet, andO_andB]

theorem soundFar_eq (cod : Bell → Option Nomm) : ∀ (dep : Nat) (nom : Nomm) (ned : NeedOrd),
    soundFar cod dep nom ned = soundFarH cod dep nom ned
  | 0, nom, ned => sfAt_eq cod 0 _ (fun h => absurd rfl h) nom ned
  | d + 1, nom, ned => sfAt_eq cod (d + 1) _ (fun _ m nd => soundFar_eq cod d m nd) nom ned

/-! ## The state of `+run-shape`'s arms: `id.gen` and `sofs.gen` -/

/-- `gen` of an arm of the shape run: the model's state is `id.gen` and the set `sofs.gen`; the rest of `gen`
is what `g`, `soft`, `sofp` and `cache` hold. -/
def genShNoun (g : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (cache : Noun)
    (s : RSt LS) : Noun :=
  genNoun { g with id := s.idg } (softFrame soft sofp cache (HoonSet.toNoun s.sofs))

/-! ## The roll of `+laze-split-sure` -/

/-- The fold of `+laze-split-sure` over the looks is `foldlM` of the gate of `+split-sure` (one text). -/
theorem splitLokS_eq (lok : LS) :
    splitLokS lok = (looks lok).foldlM (fun s axe => splitStep axe s.1 s.2) (HoonSet.empty, HoonSet.empty) :=
  splitLok_eq lok

/-- `+laze-past` where it returns. -/
theorem lazePast_cases {env : ShapeEnv} {laz : Laze LS} {nom : Nomm} {st : RSt LS} {r : Laze LS × RSt LS}
    (h : lazePast env laz nom st = some r) :
    (sureEmptyO laz.sure = true ∧ r = (laz, st)) ∨
    (sureEmptyO laz.sure = false ∧ hinted env.pure nom = some false ∧ r = (laz, st)) ∨
    (sureEmptyO laz.sure = false ∧ hinted env.pure nom = some true ∧
      r = (⟨SureO.bunt, ⟨st.idg, [], laz.sure⟩ :: laz.ents⟩, { st with idg := st.idg + 1 })) := by
  unfold lazePast at h
  cases he : sureEmptyO laz.sure with
  | true => simp only [he, ↓reduceIte, pure, StateT.pure, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  | false =>
    rcases hh : hinted env.pure nom with _ | _ | _ <;>
      simp [he, hh, shLiftS, idS, bind, StateT.bind, pure, StateT.pure] at h
    · exact Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, h.symm⟩)

/-! ## `+chase`: the loop with fuel -/

section
variable {Map : Type → Type} [HoonMap Map]

/-- `+chase` with fuel (the model is a `partial_fixpoint`). -/
def chaseN (bs : Map Blob) : Nat → Bool → Jmp → Option Jmp
  | 0, _, _ => none
  | k + 1, branch, j =>
    match HoonMap.get bs j.there with
    | none => none
    | some b =>
      match b.fin with
      | Termin.hop t =>
          if bypassable branch b then (if j.args = [] then chaseN bs k branch t else none) else some j
      | _ => some j

open Lean.Order in
/-- Where `+chase` returns, the loop with some fuel returns the same. -/
theorem chase_fuel (bs : Map Blob) (branch : Bool) :
    ∀ (j r : Jmp), chase bs branch j = some r → ∃ k, chaseN bs k branch j = some r := by
  refine chase.partial_correctness bs branch (fun j r => ∃ k, chaseN bs k branch j = some r) ?_
  intro ch ih j r he
  cases hb : HoonMap.get bs j.there with
  | none => simp [hb] at he
  | some b =>
    simp only [hb, Option.bind_some, bind, Option.bind] at he
    cases hf : b.fin with
    | hop t =>
      rw [hf] at he
      by_cases hy : bypassable branch b = true
      · by_cases ha : j.args = []
        · simp only [hy, ha, ↓reduceIte] at he
          obtain ⟨k, hk⟩ := ih _ _ he
          exact ⟨k + 1, by simp [chaseN, hb, hf, hy, ha, hk]⟩
        · simp [hy, ha] at he
      · simp only [hy, Bool.false_eq_true, ↓reduceIte] at he
        exact ⟨0 + 1, by simp [chaseN, hb, hf, hy, he]⟩
    | _ => rw [hf] at he; exact ⟨0 + 1, by simp only [chaseN, hb, hf]; simpa using he⟩
end

end Link
end Formalization

#print axioms Formalization.Link.codeNoun_tab
#print axioms Formalization.Link.gotCode_l2
#print axioms Formalization.Link.soundFar_eq
#print axioms Formalization.Link.lazePast_cases
#print axioms Formalization.Link.chase_fuel
