import proofs.Link.Molds.Regs
import proofs.Link.Analysis.Cole
import proofs.Link.Molds.Raw
import proofs.Link.Hoon.TapBy
import proofs.Total.RegFastRet

/-!
# `+register-fast` (Hoon 1165): the gates it reads

The gates that `+register-fast` reads, on raw nouns, where their models return: `+get:ju` (`rfGetJu_link`),
`+tap:in` (`rfTap_link`), `+uni:in` (`rfUni_link`), `+has:by` (`rfHasBy_link`), `+darn:so`, `+pull:so`.
**`cat3_eq`**: the model's `cat3` is the value of the link of `+cat`.  The model of the arm and its two loops are
in `RegFastTyped.lean`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Total Hoon Pill

/-! ## The gates on raw nouns -/

/-- **`+get:ju`**, where the model returns. -/
theorem rfGetJu_link (lib : Lib) (b a out gul : Noun) (tr : Trace) (h : juGetF mugF b a = some out) :
    minkR lib gul tr (C ju.get.battery (C b (C ju.battery (C a layer2)))) ju.get.battery = some (Tone.zero out) := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  exact minkR_of_nock lib gul tr (ju_get_gate layer2 juIn_pill_layer2 ju.battery b a u hu)

/-- **`+tap:in`**, where the model returns. -/
theorem rfTap_link (lib : Lib) (a B ctx out gul : Noun) (tr : Trace) (h : tapF a (A 0) = some out) :
    minkR lib gul tr (C B (C a ctx)) by.tap.arm = some (Tone.zero out) :=
  minkR_of_nock lib gul tr (by rw [tap_arm, tap_loop, h])

/-- **`+uni:in`**, where the model returns. -/
theorem rfUni_link (lib : Lib) (a b out gul : Noun) (tr : Trace) (h : setUniN a b = some out) :
    minkR lib gul tr (C in.uni.battery (C b (C in.battery (C a layer2)))) in.uni.battery = some (Tone.zero out) := by
  refine minkR_of_nock lib gul tr ?_
  unfold setUniN at h
  split at h
  · rename_i e
    injection h with h
    subst e; subst h
    nock_open in.uni.battery
    simp [nock_exec]
  · rename_i e
    rw [uni_in_gate layer2 gorIn_morIn_layer2 (setUniF_uniR _ _ _ _ h), ite_eq_right e]

/-- **`+has:by`**, where the model returns. -/
theorem rfHasBy_link (lib : Lib) (a b gul : Noun) (tr : Trace) (t : Bool) (h : hasByN a b = some t) :
    minkR lib gul tr (C by.has.battery (C b (C by.battery (C a layer2)))) by.has.battery
      = some (Tone.zero (flag t)) := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  refine minkR_of_nock lib gul tr ?_
  rw [has_gate layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b a u hu]
  by_cases e : u = A 0 <;> simp [e, loob, flag]

/-- A gate held in the context at the axis 254 (`print-ska`, Hoon 102), from what the bell knows of it: its battery (508)
and its context (1019). -/
theorem gate254 {ctx f c : Noun} (h1 : slot? 508 ctx = some f) (h2 : slot? 1019 ctx = some c) :
    ∃ s, slot? 254 ctx = some (C f (C s c)) := by
  simp only [slot?, show axisPath 508 = some ([true, true, true, true, true, true, false] ++ [false]) from rfl,
    show axisPath 1019 = some ([true, true, true, true, true, true, false] ++ [true, true]) from rfl,
    show axisPath 254 = some [true, true, true, true, true, true, false] from rfl, slotAtPath_append] at h1 h2 ⊢
  generalize slotAtPath ctx [true, true, true, true, true, true, false] = o at h1 h2 ⊢
  rcases o with _ | ⟨_ | ⟨a, _ | ⟨b, d⟩⟩⟩
  · cases h1
  · cases h1
  · cases h2
  · simp only [Option.bind_some, slotAtPath, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨b, rfl⟩

/-- **`+darn:so`** into the literal template `[[& |] batt ~]` (Hoon 1248), where the model returns. -/
theorem rfDarn_link (lib : Lib) (b : Noun) (two r : Sock) (axe : Nat) (gul : Noun) (tr : Trace)
    (h : So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))) axe two = some r) :
    minkR lib gul tr (C so.darn.battery (C (C (C (C (A 0) (A 1)) (C b (A 0))) (C (A axe) two.toNoun))
      (C so.battery Pill.lib))) so.darn.battery = some (Tone.zero r.toNoun) :=
  soDarn_link lib _ two r axe gul tr h

/-! ## `(cat 3 a b)` -/

theorem met3_eq (n : Nat) : met3 n = metF 3 n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [met3]
    split
    · rename_i h; subst h; exact (metF_zero 3).symm
    · rename_i h
      have h0 : 0 < n := Nat.pos_of_ne_zero h
      rw [metF_pos 3 n h0, ih _ (Nat.div_lt_self h0 (by decide))]

/-- `cat3` is the value of the link of `+cat` (`cat_link`). -/
theorem cat3_eq (a b : Nat) : cat3 a b = b * 2 ^ (2 ^ 3 * metF 3 a) + a := by
  rw [cat3, met3_eq, Nat.pow_mul, Nat.add_comm]

/-- The induction of `normTrap` (the trap of `+register-template`), run once here (as `proofs/Link/Support/Once.lean`): the table `RegisterTemplate` and
the table of `+register-fast` both prove that arm and could not be imported together. -/
theorem normTrap_once (s : Sock) : normTrap s = normTrap s := by
  fun_induction normTrap s <;> rfl

/-- The same for `+fast-parent`. -/
theorem fastParent_once (n : Noun) : fastParent n = fastParent n := by
  fun_induction fastParent n <;> rfl

/-- The same for `+safe`. -/
theorem safeR_once (n : Noun) : safeR n = safeR n := by
  fun_induction safeR n <;> rfl

/-! ## `+tap:in` as a list -/

/-- `tapF` on lists. -/
def tapL : Noun → List Noun → Option (List Noun)
  | Noun.atom 0, b => some b
  | Noun.cell n (Noun.cell l r), b => match tapL l b with
    | none => none
    | some x => tapL r (n :: x)
  | _, _ => none

theorem tapF_tapL : ∀ (a : Noun) (b : List Noun), tapF a (listNoun id b) = (tapL a b).map (listNoun id)
  | Noun.atom 0, b => by simp [tapF, tapL]
  | Noun.atom (_ + 1), _ => by simp [tapF, tapL]
  | Noun.cell _ (Noun.atom _), _ => by simp [tapF, tapL]
  | Noun.cell n (Noun.cell l r), b => by
    rw [tapF, tapL, tapF_tapL l b]
    cases tapL l b with
    | none => rfl
    | some x => exact tapF_tapL r (n :: x)

theorem rfTap_list {a : Noun} {l : List Noun} (h : tapL a [] = some l) : tapF a (A 0) = some (listNoun id l) := by
  rw [show tapF a (A 0) = _ from tapF_tapL a [], h]; rfl

/-! ## What the arm reads on its way -/

/-- **`+pull:so`** on an opened sock. -/
theorem rfPull_link (lib : Lib) (c : Cape) (d : Noun) (axe : Nat) (gul : Noun) (tr : Trace) (h : 1 ≤ axe) :
    minkR lib gul tr (C so.pull.battery (C (C (C c.toNoun d) (A axe)) (C so.battery Pill.lib))) so.pull.battery
      = some (Tone.zero (So.pullLoop c d axe).toNoun) :=
  soPull_link lib (Sock.mk c d) _ axe gul tr (by rw [So.pull, ite_eq_right (by omega)])

/-- The name of a clue gives the label (Hoon 1181 to 1183). -/
inductive RfLabel : Noun → Nat → Prop where
  | one (a : Nat) : RfLabel (Noun.atom a) a
  | two (a b : Nat) : RfLabel (Noun.cell (Noun.atom a) (Noun.atom b)) (cat3 a (scotUd b))

/-- The root registrations of the noun of `fore` (Hoon 1222 to 1224). -/
inductive RfRoots (fc : Cape) (fd root : Noun) : Nat → Noun → Prop where
  | no : hasByN root fd = some false → RfRoots fc fd root 5 (A 0)
  | part : hasByN root fd = some true → Ca.all fc = false → RfRoots fc fd root 6 (A 0)
  | yes {s : Noun} : hasByN root fd = some true → Ca.all fc = true → juGetF mugF fd root = some s → RfRoots fc fd root 7 s

/-- The registrations of the battery of `fore` (Hoon 1227 to 1230). -/
inductive RfBatts (fc : Cape) (fd batt : Noun) : Noun → Prop where
  | atom {c : Cape} {k : Nat} : So.pullLoop fc fd 2 = Sock.mk c (Noun.atom k) → RfBatts fc fd batt (A 0)
  | part {c : Cape} {h t : Noun} : So.pullLoop fc fd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = false → RfBatts fc fd batt (A 0)
  | yes {c : Cape} {h t s : Noun} : So.pullLoop fc fd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = true →
      juGetF mugF (Noun.cell h t) batt = some s → RfBatts fc fd batt s

end Link
end Formalization
