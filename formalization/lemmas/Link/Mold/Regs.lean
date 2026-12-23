import lemmas.Link.L2Base
import lemmas.Link.Mold.Sock
import lemmas.Link.Mold.Anno
import lemmas.Total.RegFast
import lemmas.Link.StdLib
import lemmas.Hoon.Layer2
import lemmas.Hoon.Ju

/-!
# The mold `regs` (`+$  regs`, Hoon line 712) and the jugs on raw nouns (helper k4)

The model's type is `Total.Regs` (`lemmas/Total/RegFast.lean`), a structure of five NOUNS: its jugs are not opened, so
no class of maps is needed.  `+has:ju` and `+put:ju` are the models `Hoon.juHasF`, `Hoon.juPutF` at `mugF`, which
return on every noun that is a treap; their links are the gates of `lemmas/Hoon/Ju.lean` moved to `minkR`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon

theorem Regs.toNoun_mk (a b c d e : Noun) : (Total.Regs.mk a b c d e).toNoun = C a (C b (C c (C d e))) := rfl

/-- The pill's second layer has what the jug arms read (`Compiler.juIn_layer2`, whose module does not build here). -/
theorem juIn_l2 : JuIn mugF Pill.layer2 :=
  ⟨Pill.by.arm_at, Pill.in.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

/-- **`+has:ju`** on nouns, where the model returns. -/
theorem juHas_l2 (lib : Lib) (b c a gul : Noun) (tr : Trace) (t : Bool) (h : juHasF mugF b c a = some t) :
    minkR lib gul tr (C Pill.ju.has.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.has.battery
      = some (Tone.zero (flag t)) :=
  minkR_of_nock lib gul tr (by rw [ju_has_gate Pill.layer2 juIn_l2 b c a t h]; cases t <;> rfl)

/-- **`+put:ju`** on nouns, where the model returns. -/
theorem juPut_l2 (lib : Lib) (b c a out gul : Noun) (tr : Trace) (h : juPutF mugF b c a = some out) :
    minkR lib gul tr (C Pill.ju.put.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.put.battery
      = some (Tone.zero out) :=
  minkR_of_nock lib gul tr (ju_put_gate Pill.layer2 juIn_l2 b c a out h)

/-- The two as conditional simp lemmas: the value is written on the right, so nothing is left to guess. -/
theorem juHas_l2_s (lib : Lib) (b c a gul : Noun) (tr : Trace) (h : (juHasF mugF b c a).isSome = true) :
    minkR lib gul tr (C Pill.ju.has.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.has.battery
      = some (Tone.zero (flag ((juHasF mugF b c a).getD false))) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  rw [juHas_l2 lib b c a gul tr t ht, ht]; rfl

theorem juPut_l2_s (lib : Lib) (b c a gul : Noun) (tr : Trace) (h : (juPutF mugF b c a).isSome = true) :
    minkR lib gul tr (C Pill.ju.put.battery (C (C b c) (C Pill.ju.battery (C a Pill.layer2)))) Pill.ju.put.battery
      = some (Tone.zero ((juPutF mugF b c a).getD (A 0))) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  rw [juPut_l2 lib b c a t gul tr ht, ht]; rfl

/-! ## The loop of `+index-arms` -/

/-- `Total.indexLoop` with the calls in `match`es (its induction then names what each call returned). -/
def indexLoopR (pax : Noun) : Noun → Noun → Option Noun
  | Noun.atom _, _ => none
  | Noun.cell (Noun.atom k) t, arms => juPutF mugF (C (Noun.atom k) t) pax arms
  | Noun.cell (Noun.cell a b) (Noun.atom k), arms =>
    match juPutF mugF (C (Noun.cell a b) (Noun.atom k)) pax arms with
    | none => none
    | some a1 => indexLoopR pax (Noun.cell a b) a1
  | Noun.cell (Noun.cell a b) (Noun.cell c d), arms =>
    match juPutF mugF (C (Noun.cell a b) (Noun.cell c d)) pax arms with
    | none => none
    | some a1 =>
      match indexLoopR pax (Noun.cell a b) a1 with
      | none => none
      | some a2 => indexLoopR pax (Noun.cell c d) a2

theorem indexLoop_eq (pax : Noun) : ∀ batt arms : Noun, Total.indexLoop pax batt arms = indexLoopR pax batt arms
  | Noun.atom _, _ => by simp [Total.indexLoop, indexLoopR]
  | Noun.cell (Noun.atom k) t, arms => by
    rw [Total.indexLoop, indexLoopR]; cases juPutF mugF (C (Noun.atom k) t) pax arms <;> rfl
  | Noun.cell (Noun.cell a b) (Noun.atom k), arms => by
    rw [Total.indexLoop, indexLoopR]
    cases juPutF mugF (C (Noun.cell a b) (Noun.atom k)) pax arms with
    | none => rfl
    | some a1 =>
      simp only [Option.bind_some]
      rw [indexLoop_eq pax (Noun.cell a b) a1]
      cases indexLoopR pax (Noun.cell a b) a1 <;> rfl
  | Noun.cell (Noun.cell a b) (Noun.cell c d), arms => by
    rw [Total.indexLoop, indexLoopR]
    cases juPutF mugF (C (Noun.cell a b) (Noun.cell c d)) pax arms with
    | none => rfl
    | some a1 =>
      simp only [Option.bind_some]
      rw [indexLoop_eq pax (Noun.cell a b) a1]
      cases indexLoopR pax (Noun.cell a b) a1 with
      | none => rfl
      | some a2 => simp only [Option.bind_some]; exact indexLoop_eq pax (Noun.cell c d) a2

/-! ## `+register-template` -/

/-- The normalizing trap of `+register-template` on the template: `Bake.normCD` with its calls in `match`es. -/
def normTrap : Sock → Option Sock
  | Sock.void => none
  | Sock.mk Cape.no _ => some (Sock.mk Cape.no (A 0))
  | Sock.mk Cape.yes d => some (Sock.mk Cape.yes d)
  | Sock.mk (Cape.cell _ _) (Noun.atom _) => none
  | Sock.mk (Cape.cell h t) (Noun.cell dh dt) =>
    match normTrap (Sock.mk h dh) with
    | some (Sock.mk c1 d1) =>
      match normTrap (Sock.mk t dt) with
      | some (Sock.mk c2 d2) =>
        some (if c1 = Cape.no ∧ c2 = Cape.no then Sock.mk Cape.no (A 0) else
          Sock.mk (if (c1 = Cape.yes ∨ c1 = Cape.no) ∧ c1 = c2 then c1 else Cape.cell c1 c2) (C d1 d2))
      | _ => none
    | _ => none
termination_by s => So.depth s
decreasing_by all_goals simp only [So.depth, So.capeDepth]; omega

theorem normTrap_mk : ∀ (c : Cape) (d : Noun),
    normTrap (Sock.mk c d) = (Bake.normCD c d).map fun p => Sock.mk p.1 p.2
  | Cape.no, _ => by simp [normTrap, Bake.normCD]
  | Cape.yes, _ => by simp [normTrap, Bake.normCD]
  | Cape.cell _ _, Noun.atom _ => by simp [normTrap, Bake.normCD]
  | Cape.cell h t, Noun.cell dh dt => by
    rw [normTrap, normTrap_mk h dh, normTrap_mk t dt, Bake.normCD]
    cases Bake.normCD h dh with
    | none => rfl
    | some l =>
      cases Bake.normCD t dt with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.bind_some]
        split <;> rfl

/-- What `Total.registerTemplateN` went through where it returns: the normalized template, the answer of `+has:ju`,
the battery (known, a cell), the two writes that every registration makes and the one that its path chooses. -/
theorem registerTemplate_inv {pax clue : Noun} {tem : Sock} {reg r : Total.Regs}
    (h : Total.registerTemplateN pax tem clue reg = some r) :
    ∃ c d nc nd, tem = Sock.mk c d ∧ normTrap (Sock.mk c d) = some (Sock.mk nc nd) ∧
      ((juHasF mugF pax (C nc.toNoun nd) reg.core = some true ∧ r = reg) ∨
       (juHasF mugF pax (C nc.toNoun nd) reg.core = some false ∧
        ∃ bh bt e core arms, nd = Noun.cell (Noun.cell bh bt) e ∧
          (nc = Cape.yes ∨ ∃ bc t, nc = Cape.cell bc t ∧ Ca.all bc = true) ∧
          juPutF mugF pax (C nc.toNoun nd) reg.core = some core ∧
          Total.indexArms (C bh bt) pax reg.arms = some arms ∧
          ((∃ p root, pax = Noun.cell p (Noun.atom 0) ∧ Ca.all nc = true ∧ juPutF mugF nd pax reg.root = some root ∧
              r = ⟨root, core, reg.batt, arms, C (C pax (C (C nc.toNoun nd) clue)) reg.new⟩) ∨
           (Total.isRootPax pax = false ∧ ∃ b', juPutF mugF (C bh bt) pax reg.batt = some b' ∧
              r = ⟨reg.root, core, b', arms, C (C pax (C (C nc.toNoun nd) clue)) reg.new⟩)))) := by
  cases tem with
  | void => cases h
  | mk c d =>
    simp only [Total.registerTemplateN, Option.bind_eq_some_iff] at h
    obtain ⟨⟨nc, nd⟩, hn, h⟩ := h
    refine ⟨c, d, nc, nd, rfl, by rw [normTrap_mk, hn]; rfl, ?_⟩
    simp only [Total.regTem, Option.bind_eq_some_iff] at h
    obtain ⟨has, hh, h⟩ := h
    cases has with
    | true => exact .inl ⟨hh, by simpa using h.symm⟩
    | false =>
      refine .inr ⟨hh, ?_⟩
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      case h_2 => cases h
      case h_1 bc bh bt hb =>
        split at h
        · cases h
        rename_i ha
        have ha : Ca.all bc = true := by simpa using ha
        obtain ⟨e, rfl, hc⟩ : ∃ e, nd = Noun.cell (Noun.cell bh bt) e ∧
            (nc = Cape.yes ∨ ∃ bc t, nc = Cape.cell bc t ∧ Ca.all bc = true) := by
          cases nc <;> cases nd <;> simp_all [So.hed, Sock.dunno, Ca.all]
        simp only [Total.regPut, Option.bind_eq_some_iff] at h
        obtain ⟨core, h1, arms, h2, h⟩ := h
        refine ⟨bh, bt, e, core, arms, rfl, hc, h1, h2, ?_⟩
        by_cases hp : Total.isRootPax pax = true
        · rw [if_pos hp] at h
          split at h
          · cases h
          rename_i hal
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨root, h3, rfl⟩ := h
          refine .inl ?_
          rcases pax with k | ⟨p, _ | k⟩
          · simp [Total.isRootPax] at hp
          · rename_i k
            cases k with
            | zero => exact ⟨p, root, rfl, by simpa using hal, h3, rfl⟩
            | succ k => simp [Total.isRootPax] at hp
          · simp [Total.isRootPax] at hp
        · rw [if_neg hp] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', h3, rfl⟩ := h
          exact .inr ⟨by simpa using hp, b', h3, rfl⟩

end Link
end Formalization

#print axioms Formalization.Link.juHas_l2
#print axioms Formalization.Link.juPut_l2
#print axioms Formalization.Link.indexLoop_eq
#print axioms Formalization.Link.registerTemplate_inv
