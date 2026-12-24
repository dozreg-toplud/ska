import lemmas.Link.Mold.Regs
import lemmas.Link.Mold.Cole
import lemmas.Link.Mold.Raw
import lemmas.Hoon.TapBy
import lemmas.Total.RegFastRet

/-!
# `+register-fast` (Hoon 1109), helper k25

The model `Total.registerFastN` keeps the sets and the jugs as raw nouns and is partial.

* The gates that it reads, on raw nouns, where the model returns: `+get:ju` (`rfGetJu_l2`), `+tap:in` (`rfTap_l2`),
  `+uni:in` (`rfUni_l2`), `+has:by` (`rfHasBy_l2`).
* **`cat3_eq`**: the model's `cat3` is the value of the link of `+cat`.
* **`rfPastL`, `rfSockK`**: `past-loop` and `sock-loop` on lists, each `match` naming what a call returned.  In the Hoon
  the two call each other; here `sock-loop` is given what `past-loop` returns on the rest (`k`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Total Hoon Pill

/-! ## The gates on raw nouns -/

/-- **`+get:ju`**, where the model returns. -/
theorem rfGetJu_l2 (lib : Lib) (b a out gul : Noun) (tr : Trace) (h : juGetF mugF b a = some out) :
    minkR lib gul tr (C ju.get.battery (C b (C ju.battery (C a layer2)))) ju.get.battery = some (Tone.zero out) := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  exact minkR_of_nock lib gul tr (ju_get_gate layer2 juIn_l2 ju.battery b a u hu)

/-- **`+tap:in`**, where the model returns. -/
theorem rfTap_l2 (lib : Lib) (a B ctx out gul : Noun) (tr : Trace) (h : tapF a (A 0) = some out) :
    minkR lib gul tr (C B (C a ctx)) by.tap.arm = some (Tone.zero out) :=
  minkR_of_nock lib gul tr (by rw [tap_arm, tap_loop, h])

/-- **`+uni:in`**, where the model returns. -/
theorem rfUni_l2 (lib : Lib) (a b out gul : Noun) (tr : Trace) (h : setUniN a b = some out) :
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
    rw [uni_in_gate layer2 gorIn_morIn_layer2 (setUniF_uniR _ _ _ _ h), if_neg e]

/-- **`+has:by`**, where the model returns. -/
theorem rfHasBy_l2 (lib : Lib) (a b gul : Noun) (tr : Trace) (t : Bool) (h : hasByN a b = some t) :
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

/-- **`+darn:so`** into the literal template `[[& |] batt ~]` (Hoon 1186), where the model returns. -/
theorem rfDarn_l2 (lib : Lib) (b : Noun) (two r : Sock) (axe : Nat) (gul : Noun) (tr : Trace)
    (h : So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))) axe two = some r) :
    minkR lib gul tr (C so.darn.battery (C (C (C (C (A 0) (A 1)) (C b (A 0))) (C (A axe) two.toNoun))
      (C so.battery Pill.lib))) so.darn.battery = some (Tone.zero r.toNoun) :=
  soDarn_l2 lib _ two r axe gul tr h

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

/-- `cat3` is the value of the link of `+cat` (`cat_l2`). -/
theorem cat3_eq (a b : Nat) : cat3 a b = b * 2 ^ (2 ^ 3 * metF 3 a) + a := by
  rw [cat3, met3_eq, Nat.pow_mul, Nat.add_comm]

/-- The induction of `normTrap` (the trap of `+register-template`), run once here (as Mold/Once.lean): the table `RegT` and
the table of `+register-fast` both prove that arm and could not be imported together. -/
theorem normTrap_once (s : Sock) : normTrap s = normTrap s := by
  fun_induction normTrap s <;> rfl

/-- The same for `+fast-parent` (table `Spot`). -/
theorem fastParent_once (n : Noun) : fastParent n = fastParent n := by
  fun_induction fastParent n <;> rfl

/-- The same for `+safe` (table `Spot`). -/
theorem safeR_once (n : Noun) : safeR n = safeR n := by
  fun_induction safeR n <;> rfl

/-! ## The two loops -/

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

/-- `sock-loop` (Hoon 1178 to 1190); `k`: what `past-loop` returns on the rest of the paths. -/
def rfSockK (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) (p : Noun)
    (k : Option (Bool × Regs)) : List Noun → Option (Bool × Regs)
  | [] => k
  | s :: t =>
    match sockOfNoun? s with
    | none => none
    | some i =>
      match So.huge i fore with
      | none => none
      | some false => rfSockK label fore battD axis cl reg p k t
      | some true =>
        match So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C battD (A 0))) axis i with
        | none => none
        | some tem =>
          match registerTemplateN (C (A label) p) tem cl reg with
          | none => none
          | some r => some (false, r)

/-- `past-loop` (Hoon 1171 to 1190). -/
def rfPastL (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) :
    List Noun → Option (Bool × Regs)
  | [] => some (true, reg)
  | p :: t =>
    match juGetF mugF p reg.core with
    | none => none
    | some set =>
      match tapL set [] with
      | none => none
      | some socks => rfSockK label fore battD axis cl reg p (rfPastL label fore battD axis cl reg t) socks

theorem rfSockK_eq (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) (p : Noun)
    (k : Option (Bool × Regs)) : ∀ l : List Noun,
    ((rfSocks fore battD axis (listNoun id l)).bind fun m =>
      match m with
      | some tem => (registerTemplateN (C (A label) p) tem cl reg).map fun r => (false, r)
      | none => k) = rfSockK label fore battD axis cl reg p k l
  | [] => rfl
  | s :: t => by
    have ih := rfSockK_eq label fore battD axis cl reg p k t
    rw [rfSockK]
    show ((rfSocks fore battD axis (Noun.cell s (listNoun id t))).bind _) = _
    rw [rfSocks]
    cases sockOfNoun? s with
    | none => rfl
    | some i =>
      simp only [Option.bind_some]
      cases So.huge i fore with
      | none => rfl
      | some h =>
        cases h with
        | false => simpa using ih
        | true =>
          simp only [Option.bind_some, if_true]
          cases So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C battD (A 0))) axis i with
          | none => rfl
          | some tem =>
            simp only [Option.map_some, Option.bind_some]
            cases registerTemplateN (C (A label) p) tem cl reg <;> rfl

theorem rfPastL_eq (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) :
    ∀ l : List Noun, rfPast label fore battD axis cl reg (listNoun id l) = rfPastL label fore battD axis cl reg l
  | [] => rfl
  | p :: t => by
    have ih := rfPastL_eq label fore battD axis cl reg t
    show rfPast label fore battD axis cl reg (Noun.cell p (listNoun id t)) = _
    rw [rfPast, rfPastL]
    cases juGetF mugF p reg.core with
    | none => rfl
    | some set =>
      simp only [Option.bind_some]
      rw [show tapF set (A 0) = _ from tapF_tapL set []]
      cases tapL set [] with
      | none => rfl
      | some socks =>
        simp only [Option.map_some, Option.bind_some]
        rw [← rfSockK_eq, ih]
        congr 1

/-! ## The arm: which way a call went -/

/-- **`+pull:so`** on an opened sock. -/
theorem rfPull_l2 (lib : Lib) (c : Cape) (d : Noun) (axe : Nat) (gul : Noun) (tr : Trace) (h : 1 ≤ axe) :
    minkR lib gul tr (C so.pull.battery (C (C (C c.toNoun d) (A axe)) (C so.battery Pill.lib))) so.pull.battery
      = some (Tone.zero (So.pullLoop c d axe).toNoun) :=
  soPull_l2 lib (Sock.mk c d) _ axe gul tr (by rw [So.pull, if_neg (by omega)])

/-- The name of a clue gives the label (Hoon 1125 to 1127). -/
inductive RfLabel : Noun → Nat → Prop where
  | one (a : Nat) : RfLabel (Noun.atom a) a
  | two (a b : Nat) : RfLabel (Noun.cell (Noun.atom a) (Noun.atom b)) (cat3 a (scotUd b))

/-- The root registrations of the noun of `fore` (Hoon 1166 to 1168). -/
inductive RfRoots (fc : Cape) (fd root : Noun) : Nat → Noun → Prop where
  | no : hasByN root fd = some false → RfRoots fc fd root 5 (A 0)
  | part : hasByN root fd = some true → Ca.all fc = false → RfRoots fc fd root 6 (A 0)
  | yes {s : Noun} : hasByN root fd = some true → Ca.all fc = true → juGetF mugF fd root = some s → RfRoots fc fd root 7 s

/-- The registrations of the battery of `fore` (Hoon 1171 to 1174). -/
inductive RfBatts (fc : Cape) (fd batt : Noun) : Noun → Prop where
  | atom {c : Cape} {k : Nat} : So.pullLoop fc fd 2 = Sock.mk c (Noun.atom k) → RfBatts fc fd batt (A 0)
  | part {c : Cape} {h t : Noun} : So.pullLoop fc fd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = false → RfBatts fc fd batt (A 0)
  | yes {c : Cape} {h t s : Noun} : So.pullLoop fc fd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = true →
      juGetF mugF (Noun.cell h t) batt = some s → RfBatts fc fd batt s

/-- The way of a registration whose label is sane (Hoon 1132 to 1195), `cl` the clue, `dad` its parent. -/
inductive RfReg (reg : Regs) (label : Nat) (cl dad : Noun) (pc : Cape) (pd : Noun) : Nat → Bool × Regs → Prop where
  | noDad : fastParent dad = none → RfReg reg label cl dad pc pd 2 (false, reg)
  | rootPart : fastParent dad = some none → Ca.all pc = false → RfReg reg label cl dad pc pd 2 (false, reg)
  | rootAtom {k : Nat} : fastParent dad = some none → Ca.all pc = true → pd = Noun.atom k → RfReg reg label cl dad pc pd 2 (false, reg)
  | rootHead {k : Nat} {t : Noun} : fastParent dad = some none → Ca.all pc = true → pd = Noun.cell (Noun.atom k) t →
      RfReg reg label cl dad pc pd 2 (false, reg)
  | root {a b t : Noun} {g : Regs} : fastParent dad = some none → Ca.all pc = true → pd = Noun.cell (Noun.cell a b) t →
      registerTemplateN (C (A label) (A 0)) (Sock.mk pc pd) cl reg = some g → RfReg reg label cl dad pc pd 3 (false, g)
  | low {ax : Nat} : fastParent dad = some (some ax) → ¬ 1 < ax → RfReg reg label cl dad pc pd 4 (false, reg)
  | left {ax : Nat} : fastParent dad = some (some ax) → 1 < ax → cap ax ≠ 3 → RfReg reg label cl dad pc pd 4 (false, reg)
  | battAtom {ax k : Nat} {c : Cape} : fastParent dad = some (some ax) → 1 < ax → cap ax = 3 →
      So.pullLoop pc pd 2 = Sock.mk c (Noun.atom k) → RfReg reg label cl dad pc pd 4 (false, reg)
  | battPart {ax : Nat} {c : Cape} {h t : Noun} : fastParent dad = some (some ax) → 1 < ax → cap ax = 3 →
      So.pullLoop pc pd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = false → RfReg reg label cl dad pc pd 4 (false, reg)
  | child {ax k : Nat} {c fc : Cape} {h t fd s1 s2 u : Noun} {l : List Noun} {r : Bool × Regs} :
      fastParent dad = some (some ax) → 1 < ax → cap ax = 3 →
      So.pullLoop pc pd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = true → So.pullLoop pc pd ax = Sock.mk fc fd →
      RfRoots fc fd reg.root k s1 → RfBatts fc fd reg.batt s2 → setUniN s1 s2 = some u →
      tapF u (A 0) = some (listNoun id l) → rfPastL label (Sock.mk fc fd) (Noun.cell h t) ax cl reg l = some r →
      RfReg reg label cl dad pc pd k r

theorem rfRoots_of {fc : Cape} {fd s : Noun} {reg : Regs} (h : rfRootSet fc fd reg = some s) :
    ∃ k, RfRoots fc fd reg.root k s := by
  obtain ⟨t, h1, h⟩ := Option.bind_eq_some_iff.1 h
  cases t with
  | false => cases h; exact ⟨_, .no h1⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    split at h
    · cases h; exact ⟨_, .part h1 (by rename_i hz; simpa using hz)⟩
    · exact ⟨_, .yes h1 (by rename_i hz; simpa using hz) h⟩

theorem rfBatts_of {fc : Cape} {fd s : Noun} {reg : Regs} (h : rfBattSet fc fd reg = some s) :
    RfBatts fc fd reg.batt s := by
  unfold rfBattSet at h
  obtain ⟨c, d, e⟩ := pullLoop_mk 2 fc fd
  rw [e] at h
  cases d with
  | atom k => cases h; exact .atom e
  | cell a b =>
    dsimp only at h
    split at h
    · exact .yes e (by rename_i hz; exact hz) h
    · cases h; exact .part e (by rename_i hz; simpa using hz)

theorem tapF_listNoun {a x : Noun} (h : tapF a (A 0) = some x) : ∃ l : List Noun, x = listNoun id l := by
  rw [show tapF a (A 0) = _ from tapF_tapL a []] at h
  obtain ⟨l, -, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨l, e.symm⟩

/-- **The ways of `+register-fast`** from the label on, read off the model. -/
theorem rfReg_of {label : Nat} {dh dt pd name rest : Noun} {pc cc : Cape} {reg : Regs} {r : Bool × Regs}
    (hc : Ca.all cc = true) (hl : labelOf name = some label) (hs : saneTas label = true)
    (h : registerFastN (Sock.mk cc (Noun.cell name (Noun.cell (Noun.cell dh dt) rest))) (Sock.mk pc pd) reg = some r) :
    ∃ k, RfReg reg label (Noun.cell name (Noun.cell (Noun.cell dh dt) rest)) (Noun.cell dh dt) pc pd k r := by
  simp only [registerFastN, hc, hl, hs, Bool.not_true, Bool.false_eq_true, if_false] at h
  split at h
  · cases h; exact ⟨_, .noDad ‹_›⟩
  · rename_i hp
    split at h
    · cases h; exact ⟨_, .rootPart hp (by rename_i hz; simpa using hz)⟩
    · rename_i ha
      have ha : Ca.all pc = true := by simpa using ha
      rcases pd with k | ⟨k | ⟨a, b⟩, t⟩
      · cases h; exact ⟨_, .rootAtom hp ha rfl⟩
      · cases h; exact ⟨_, .rootHead hp ha rfl⟩
      · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨_, .root hp ha rfl hg⟩
  · rename_i ax hp
    by_cases h1 : 1 < ax
    · by_cases h3 : cap ax = 3
      · rw [if_neg (by simp [h1, h3])] at h
        obtain ⟨c, d, e⟩ := pullLoop_mk 2 pc pd
        rw [e] at h
        cases d with
        | atom k => cases h; exact ⟨_, .battAtom hp h1 h3 e⟩
        | cell a b =>
          dsimp only at h
          split at h
          · cases h; exact ⟨_, .battPart hp h1 h3 e (by rename_i hz; simpa using hz)⟩
          · rename_i hb
            obtain ⟨fc, fd, ef⟩ := pullLoop_mk ax pc pd
            obtain ⟨past, hq, h⟩ := Option.bind_eq_some_iff.1 h
            rw [ef] at hq h
            obtain ⟨s1, r1, hq⟩ := Option.bind_eq_some_iff.1 hq
            obtain ⟨s2, r2, hq⟩ := Option.bind_eq_some_iff.1 hq
            obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.1 hq
            obtain ⟨l, rfl⟩ := tapF_listNoun ht
            rw [rfPastL_eq] at h
            obtain ⟨k, hr⟩ := rfRoots_of r1
            exact ⟨k, .child hp h1 h3 e (by simpa using hb) ef hr (rfBatts_of r2) hu ht h⟩
      · rw [if_pos (by simp [h3])] at h
        cases h; exact ⟨_, .left hp h1 h3⟩
    · rw [if_pos (by simp [h1])] at h
      cases h; exact ⟨_, .low hp h1⟩

/-- **Which way a call of `+register-fast` went** (Hoon 1109 to 1195); the number is the part of the proof
that runs it (the variants `@w0` .. `@w7` of the entry). -/
inductive RfWay (reg : Regs) : Nat → Sock → Sock → Bool × Regs → Prop where
  | clueVoid (p : Sock) : RfWay reg 0 Sock.void p (false, reg)
  | prodVoid (c : Cape) (d : Noun) : RfWay reg 0 (Sock.mk c d) Sock.void (false, reg)
  | cluePart {c pc : Cape} {d pd : Noun} : Ca.all c = false → RfWay reg 0 (Sock.mk c d) (Sock.mk pc pd) (false, reg)
  | clueAtom {c pc : Cape} {k : Nat} {pd : Noun} : Ca.all c = true →
      RfWay reg 0 (Sock.mk c (Noun.atom k)) (Sock.mk pc pd) (false, reg)
  | clueShort {c pc : Cape} {n pd : Noun} {k : Nat} : Ca.all c = true →
      RfWay reg 0 (Sock.mk c (Noun.cell n (Noun.atom k))) (Sock.mk pc pd) (false, reg)
  | dadAtom {c pc : Cape} {n t pd : Noun} {k : Nat} : Ca.all c = true →
      RfWay reg 0 (Sock.mk c (Noun.cell n (Noun.cell (Noun.atom k) t))) (Sock.mk pc pd) (false, reg)
  | nameHead {c pc : Cape} {x y z dh dt t pd : Noun} : Ca.all c = true →
      RfWay reg 0 (Sock.mk c (Noun.cell (Noun.cell (Noun.cell x y) z) (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) (false, reg)
  | nameTail {c pc : Cape} {k : Nat} {y z dh dt t pd : Noun} : Ca.all c = true →
      RfWay reg 0 (Sock.mk c (Noun.cell (Noun.cell (Noun.atom k) (Noun.cell y z)) (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) (false, reg)
  | insane {c pc : Cape} {n dh dt t pd : Noun} {label : Nat} : Ca.all c = true → RfLabel n label → saneTas label = false →
      RfWay reg 1 (Sock.mk c (Noun.cell n (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) (false, reg)
  | reg {c pc : Cape} {n dh dt t pd : Noun} {label k : Nat} {r : Bool × Regs} : Ca.all c = true → RfLabel n label →
      saneTas label = true → RfReg reg label (Noun.cell n (Noun.cell (Noun.cell dh dt) t)) (Noun.cell dh dt) pc pd k r →
      RfWay reg k (Sock.mk c (Noun.cell n (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) r

theorem rfWay_of {clue prod : Sock} {reg : Regs} {r : Bool × Regs} (h : registerFastN clue prod reg = some r) :
    ∃ k, RfWay reg k clue prod r := by
  rcases clue with _ | ⟨cc, cd⟩
  · cases h; exact ⟨_, .clueVoid _⟩
  rcases prod with _ | ⟨pc, pd⟩
  · cases h; exact ⟨_, .prodVoid _ _⟩
  cases hc : Ca.all cc with
  | false => simp only [registerFastN, hc, Bool.not_false, if_true] at h; cases h; exact ⟨_, .cluePart hc⟩
  | true =>
    rcases cd with k | ⟨n, k | ⟨k | ⟨dh, dt⟩, t⟩⟩
    · simp only [registerFastN, hc, Bool.not_true, Bool.false_eq_true, if_false] at h; cases h; exact ⟨_, .clueAtom hc⟩
    · simp only [registerFastN, hc, Bool.not_true, Bool.false_eq_true, if_false] at h; cases h; exact ⟨_, .clueShort hc⟩
    · simp only [registerFastN, hc, Bool.not_true, Bool.false_eq_true, if_false] at h; cases h; exact ⟨_, .dadAtom hc⟩
    · have key : ∀ label, labelOf n = some label → RfLabel n label →
          ∃ k, RfWay reg k (Sock.mk cc (Noun.cell n (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) r := by
        intro label hl hL
        cases hs : saneTas label with
        | false =>
          simp only [registerFastN, hc, hl, hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] at h
          cases h; exact ⟨_, .insane hc hL hs⟩
        | true => obtain ⟨k, hr⟩ := rfReg_of hc hl hs h; exact ⟨k, .reg hc hL hs hr⟩
      rcases n with a | ⟨a | ⟨x, y⟩, b | ⟨y', z⟩⟩
      · exact key a rfl (.one a)
      · exact key _ rfl (.two a b)
      · simp only [registerFastN, hc, labelOf, Bool.not_true, Bool.false_eq_true, if_false] at h; cases h; exact ⟨_, .nameTail hc⟩
      · simp only [registerFastN, hc, labelOf, Bool.not_true, Bool.false_eq_true, if_false] at h; cases h; exact ⟨_, .nameHead hc⟩
      · simp only [registerFastN, hc, labelOf, Bool.not_true, Bool.false_eq_true, if_false] at h; cases h; exact ⟨_, .nameHead hc⟩

/-- The number is one of eight. -/
theorem rfWay_split {clue prod : Sock} {reg : Regs} {k : Nat} {r : Bool × Regs} (h : RfWay reg k clue prod r) :
    RfWay reg 0 clue prod r ∨ RfWay reg 1 clue prod r ∨ RfWay reg 2 clue prod r ∨ RfWay reg 3 clue prod r ∨
    RfWay reg 4 clue prod r ∨ RfWay reg 5 clue prod r ∨ RfWay reg 6 clue prod r ∨ RfWay reg 7 clue prod r := by
  have hk : k ≤ 7 := by
    cases h
    case reg hr => cases hr <;> first | decide | (cases ‹RfRoots _ _ _ _ _› <;> decide)
    all_goals decide
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | simp [h]

/-- The cases of `RfWay` at one number and of what it holds, one goal for each way. -/
macro "rf_ways " h:ident : tactic => `(tactic|
  (cases $h:ident
   all_goals (try cases ‹RfLabel _ _›)
   all_goals (try cases ‹RfReg _ _ _ _ _ _ _ _›)
   all_goals (try cases ‹RfRoots _ _ _ _ _›)
   all_goals (try cases ‹RfBatts _ _ _ _›)
   all_goals (try subst_vars)))

end Link
end Formalization

#print axioms Formalization.Link.rfGetJu_l2
#print axioms Formalization.Link.rfTap_l2
#print axioms Formalization.Link.rfUni_l2
#print axioms Formalization.Link.rfHasBy_l2
#print axioms Formalization.Link.cat3_eq
#print axioms Formalization.Link.rfPastL_eq
#print axioms Formalization.Link.rfReg_of
#print axioms Formalization.Link.rfWay_of
