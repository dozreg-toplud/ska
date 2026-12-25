import proofs.Link.Molds.EachImm
import proofs.Link.Molds.Soft
import proofs.Link.Library.Higher
import proofs.Link.Support.MoldsGen
import proofs.Link.Support.SecondFactFold
import proofs.Model.Ska.CollapseSpecSoft

/-!
# `+crash-need`: the `+murn` that fills the registers of the need

The Hoon: `%+  murn  (flatten-need ned)  |=  x=@uvre  ?:  &(?=(%| -.atom) =(x p.atom))  ~  `[%imm 0 x]`.  The gate is no
bell: its Nock is run where the link is used (`hf`).  The context of the gate (`[sof <gate of +crash-need>]`) is written
out as far as the gate reads it, so that the rewrite fixes the register `p`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon Pill

theorem fill_filter (p : Nat) : ∀ L : List Nat,
    (L.filter (· != p)).map (fun x => Pole.imm (A 0) x) = L.filterMap (fun x => if x = p then none else some (Pole.imm (A 0) x))
  | [] => rfl
  | x :: L => by
    have ih := fill_filter p L
    by_cases h : x = p <;> simp [h, ← ih]

/-- The fill where the atom is in the register `p`: `p` itself is not filled. -/
theorem fillReg_link (lib : Lib) (L : List Nat) (p : Nat) {fp fs sof f o r d : Noun}
    (hf : ∀ (x : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C (A x) (C sof (C f (C (C o (C (C (A 1) (A p)) r)) d))))) fp
      = some (Tone.zero (unitNoun Pole.toNoun (if x = p then none else some (Pole.imm (A 0) x))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun A L) (C fp (C fs (C sof (C f (C (C o (C (C (A 1) (A p)) r)) d)))))) layer2))
      murn.battery = some (Tone.zero (listNoun Pole.toNoun ((L.filter (· != p)).map fun x => Pole.imm (A 0) x))) := by
  rw [fill_filter]
  exact murn_link lib A Pole.toNoun _ rfl (fun x _ => hf x) gul tr

/-- The fill where the atom is an immediate: every register of the need. -/
theorem fillImm_link (lib : Lib) (L : List Nat) {fp fs sof f o i r d : Noun}
    (hf : ∀ (x : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C (A x) (C sof (C f (C (C o (C (C (A 0) i) r)) d))))) fp
      = some (Tone.zero (unitNoun Pole.toNoun (some (Pole.imm (A 0) x))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun A L) (C fp (C fs (C sof (C f (C (C o (C (C (A 0) i) r)) d)))))) layer2))
      murn.battery = some (Tone.zero (listNoun Pole.toNoun (L.map fun x => Pole.imm (A 0) x))) := by
  have h : L.map (fun x => Pole.imm (A 0) x) = L.filterMap (fun x => some (Pole.imm (A 0) x)) := by
    rw [List.filterMap_eq_map']
  rw [h]
  exact murn_link lib A Pole.toNoun _ rfl (fun x _ => hf x) gul tr

theorem cms_bind {α β : Type} {m : CMS (TreapMap Hoon.mugF) α} {f : α → CMS (TreapMap Hoon.mugF) β}
    {g : GenSf (TreapMap Hoon.mugF)} {r : β × GenSf (TreapMap Hoon.mugF)} (h : (m >>= f) g = some r) :
    ∃ p, m g = some p ∧ f p.1 p.2 = some r := Option.bind_eq_some_iff.1 h

/-- **The model of `+crash-need` opened** where the mode is `%run` and it returns: the four cases (register or immediate,
block of the frame or soft entry), each with its calls. -/
theorem crashNeed_open {o : Nat} {atom : Sum Nat Nat} {ned : Need} {x : Nat} {g : GenSf (TreapMap Hoon.mugF)}
    {r : Unit × GenSf (TreapMap Hoon.mugF)} (h : crashNeedS o atom ned x g = some r) (hd : g.g.drop = false) :
    (∃ (p : Nat) (g1 : Gen (TreapMap Hoon.mugF)), atom = Sum.inr p ∧ HoonMap.get g.sofp o = Option.none ∧
      addOps o (Pole.cel p :: ((flattenNeed ned).filter (· != p)).map fun x => Pole.imm (A 0) x) g.g = some ((), g1) ∧
      g1.drop = false ∧ r = ((), ⟨g1, g.soft, g.sofp⟩)) ∨
    (∃ (p : Nat) (sp : SoftPart), atom = Sum.inr p ∧ HoonMap.get g.sofp o = some sp ∧ softAsk o p ned x g = some r) ∨
    (∃ (n : Nat) (g1 : Gen (TreapMap Hoon.mugF)), atom = Sum.inl n ∧ HoonMap.get g.sofp o = Option.none ∧
      addOps o (Pole.imm (A n) g.g.re :: Pole.cel g.g.re :: (flattenNeed ned).map fun x => Pole.imm (A 0) x)
        { g.g with re := g.g.re + 1 } = some ((), g1) ∧ g1.drop = false ∧ r = ((), ⟨g1, g.soft, g.sofp⟩)) ∨
    (∃ (n : Nat) (sp : SoftPart) (c : SoftCall) (g1 : Gen (TreapMap Hoon.mugF)), atom = Sum.inl n ∧
      HoonMap.get g.sofp o = some sp ∧ HoonMap.get g.soft sp.o = some c ∧
      addOps c.head [Pole.imm (A n) g.g.re] { g.g with re := g.g.re + 1 } = some ((), g1) ∧ g1.drop = false ∧
      softAsk o g.g.re ned x ⟨g1, g.soft, g.sofp⟩ = some r) := by
  have hdr : ∀ {o ops} {g g1 : Gen (TreapMap Hoon.mugF)}, addOps o ops g = some ((), g1) → g1.drop = g.drop :=
    fun h => drop_of h
  unfold crashNeedS at h
  obtain ⟨⟨sof, g'⟩, e0, h⟩ := cms_bind h
  cases e0
  dsimp only at h
  cases atom with
  | inr p =>
    dsimp only at h
    cases hs : HoonMap.get g.sofp o with
    | none =>
      rw [hs] at h
      obtain ⟨⟨⟨⟩, g1⟩, e1, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact Or.inl ⟨p, g1, rfl, rfl, e1, (hdr e1).trans hd, rfl⟩
    | some sp =>
      rw [hs] at h
      exact Or.inr (Or.inl ⟨p, sp, rfl, rfl, h⟩)
  | inl n =>
    dsimp only at h
    obtain ⟨⟨r0, g2⟩, e1, h⟩ := cms_bind h
    cases e1
    cases hs : HoonMap.get g.sofp o with
    | none =>
      rw [hs] at h
      obtain ⟨⟨⟨⟩, g1⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact Or.inr (Or.inr (Or.inl ⟨n, g1, rfl, rfl, e2, (hdr e2).trans hd, rfl⟩))
    | some sp =>
      rw [hs] at h
      obtain ⟨⟨hh, g3⟩, e2, h⟩ := cms_bind h
      obtain ⟨c, hc, e2⟩ := Option.map_eq_some_iff.1 e2
      cases e2
      obtain ⟨⟨⟨⟩, g4⟩, e3, h⟩ := cms_bind h
      obtain ⟨⟨⟨⟩, g1⟩, e4, e5⟩ := Option.map_eq_some_iff.1 e3
      cases e5
      exact Or.inr (Or.inr (Or.inr ⟨n, sp, c, g1, rfl, rfl, hc, e4, (hdr e4).trans hd, h⟩))

end Link
end Formalization
