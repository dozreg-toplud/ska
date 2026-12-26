import proofs.Link.Analysis.RegFast
import proofs.Link.Molds.RegsTyped

/-!
# `+register-fast` (Hoon 1162) on the typed registrations

The model is `Total.Regs.registerFast` (`proofs/Total/RegFastTyped.lean`).  The run of the Nock reads the jugs and
the sets as nouns, so the facts that the generated table takes are on the nouns of the typed jugs.

* **`rfPastT`, `rfSockT`**: `past-loop` and `sock-loop` on lists, each `match` naming what a call returned.  In the
  Hoon the two call each other; here `sock-loop` is given what `past-loop` returns on the rest (`k`).  They are the
  model's `Regs.past` (`rfPastT_eq`).
* **`RfWayT`**: which way a call went, with what the Nock reads on the way; `rfWayT_of` reads it off the model.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Total Hoon Pill SkaModel.Ana SkaModel.Jug SkaModel.Bake Compiler

/-! ## The two loops -/

/-- `sock-loop` (Hoon 1236 to 1248); `k`: what `past-loop` returns on the rest of the paths. -/
noncomputable def rfSockT (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs)
    (p : Pax) (k : Option (Bool × Regs)) : List Noun → Option (Bool × Regs)
  | [] => k
  | s :: t =>
    match sockOfNoun? s with
    | none => none
    | some i =>
      match So.huge i fore with
      | none => none
      | some false => rfSockT label fore battD axis cl reg p k t
      | some true =>
        match So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C battD (A 0))) axis i with
        | none => none
        | some tem =>
          match Regs.registerTemplate ⟨label, p.toList⟩ tem cl reg with
          | none => none
          | some r => some (false, r)

/-- `past-loop` (Hoon 1229 to 1248). -/
noncomputable def rfPastT (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) :
    List Pax → Option (Bool × Regs)
  | [] => some (true, reg)
  | p :: t =>
    match juGetF mugF p.toNoun reg.core.jugNoun with
    | none => none
    | some set =>
      match tapL set [] with
      | none => none
      | some socks => rfSockT label fore battD axis cl reg p (rfPastT label fore battD axis cl reg t) socks

theorem rfSockT_eq (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) (p : Pax)
    (k : Option (Bool × Regs)) : ∀ l : List Tem,
    rfSockT label fore battD axis cl reg p k (l.map Tem.toNoun) =
      (Regs.socks fore battD axis l).bind fun m =>
        match m with
        | some tem => (Regs.registerTemplate ⟨label, p.toList⟩ tem cl reg).map fun r => (false, r)
        | none => k
  | [] => rfl
  | i :: t => by
    have ih := rfSockT_eq label fore battD axis cl reg p k t
    simp only [List.map_cons, rfSockT, Regs.socks, Tem.toNoun, sockOfNoun?_toNoun]
    cases So.huge i.1 fore with
    | none => rfl
    | some h =>
      cases h with
      | false => simpa [Tem.toNoun] using ih
      | true =>
        simp only [Option.bind_some, ite_true]
        cases So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C battD (A 0))) axis i.1 with
        | none => rfl
        | some tem =>
          simp only [Option.map_some, Option.bind_some]
          cases Regs.registerTemplate ⟨label, p.toList⟩ tem cl reg <;> rfl

private theorem listNoun_id_inj' : ∀ {a b : List Noun}, listNoun id a = listNoun id b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listNoun] at h
  | _ :: _, [], h => by simp [listNoun] at h
  | x :: a, y :: b, h => by
    simp only [listNoun, id, Noun.cell.injEq] at h
    rw [h.1, listNoun_id_inj' h.2]

/-- `+tap:in` of a typed set, on lists. -/
theorem tapL_fs {κ : Type} [DecidableEq κ] [TKey κ] (s : FinMap κ Unit) :
    tapL (Treap.setNoun s) [] = some (((Treap.tap s).map Prod.fst).map TKey.enc) := by
  have h := tapF_fs s
  rw [show tapF (Treap.setNoun s) (A 0) = _ from tapF_tapL _ []] at h
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 h
  have e' : listNoun id l = listNoun id (((Treap.tap s).map Prod.fst).map TKey.enc) := by
    rw [e, listNoun_listN id, List.map_id]
  rw [hl, listNoun_id_inj' e']

/-- **The two loops are the model's `past-loop`.** -/
theorem rfPastT_eq (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (cl : Noun) (reg : Regs) :
    ∀ l : List Pax, rfPastT label fore battD axis cl reg l = Regs.past label fore battD axis cl reg l
  | [] => rfl
  | p :: t => by
    have ih := rfPastT_eq label fore battD axis cl reg t
    have hg : juGetF mugF p.toNoun reg.core.jugNoun = some (Treap.setNoun (getJu reg.core p)) :=
      juGetF_jug reg.core p
    rw [rfPastT, Regs.past, hg]
    simp only [tapL_fs]
    rw [show (List.map TKey.enc (List.map Prod.fst (Treap.tap (getJu reg.core p))))
        = (List.map Prod.fst (Treap.tap (getJu reg.core p))).map Tem.toNoun from rfl, rfSockT_eq, ih]
    rfl

/-! ## The arm: which way a call went -/

/-- `+has:by` on the noun of a typed jug. -/
theorem hasByN_jug {κ ν : Type} [DecidableEq κ] [TKey κ] [TKey ν] (a : FinMap κ (FinMap ν Unit)) (k : κ) :
    hasByN a.jugNoun (TKey.enc k) = some (Treap.has a k) := by
  unfold hasByN
  rw [show getF mugF (TKey.enc k) a.jugNoun = _ from FinMap.getF_toNoun _ a k]
  show some _ = some (Option.isSome (a.get k))
  cases a.get k <;> simp [unitNoun]

/-- The way of a registration whose label is sane (Hoon 1185 to 1248), `cl` the clue, `dad` its parent. -/
inductive RfRegT (reg : Regs) (label : Nat) (cl dad : Noun) (pc : Cape) (pd : Noun) : Nat → Bool × Regs → Prop where
  | noDad : fastParent dad = none → RfRegT reg label cl dad pc pd 2 (false, reg)
  | rootPart : fastParent dad = some none → Ca.all pc = false → RfRegT reg label cl dad pc pd 2 (false, reg)
  | rootAtom {k : Nat} : fastParent dad = some none → Ca.all pc = true → pd = Noun.atom k →
      RfRegT reg label cl dad pc pd 2 (false, reg)
  | rootHead {k : Nat} {t : Noun} : fastParent dad = some none → Ca.all pc = true → pd = Noun.cell (Noun.atom k) t →
      RfRegT reg label cl dad pc pd 2 (false, reg)
  | root {a b t : Noun} {g : Regs} : fastParent dad = some none → Ca.all pc = true →
      pd = Noun.cell (Noun.cell a b) t →
      Regs.registerTemplate ⟨label, []⟩ (Sock.mk pc pd) cl reg = some g → RfRegT reg label cl dad pc pd 3 (false, g)
  | low {ax : Nat} : fastParent dad = some (some ax) → ¬ 1 < ax → RfRegT reg label cl dad pc pd 4 (false, reg)
  | left {ax : Nat} : fastParent dad = some (some ax) → 1 < ax → cap ax ≠ 3 →
      RfRegT reg label cl dad pc pd 4 (false, reg)
  | battAtom {ax k : Nat} {c : Cape} : fastParent dad = some (some ax) → 1 < ax → cap ax = 3 →
      So.pullLoop pc pd 2 = Sock.mk c (Noun.atom k) → RfRegT reg label cl dad pc pd 4 (false, reg)
  | battPart {ax : Nat} {c : Cape} {h t : Noun} : fastParent dad = some (some ax) → 1 < ax → cap ax = 3 →
      So.pullLoop pc pd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = false → RfRegT reg label cl dad pc pd 4 (false, reg)
  | child {ax k : Nat} {c fc : Cape} {h t fd s1 s2 u : Noun} {l : List Pax} {r : Bool × Regs} :
      fastParent dad = some (some ax) → 1 < ax → cap ax = 3 →
      So.pullLoop pc pd 2 = Sock.mk c (Noun.cell h t) → Ca.all c = true → So.pullLoop pc pd ax = Sock.mk fc fd →
      RfRoots fc fd reg.root.jugNoun k s1 → RfBatts fc fd reg.batt.jugNoun s2 → setUniN s1 s2 = some u →
      tapF u (A 0) = some (listNoun Pax.toNoun l) →
      rfPastT label (Sock.mk fc fd) (Noun.cell h t) ax cl reg l = some r →
      RfRegT reg label cl dad pc pd k r

theorem rfRootsT (fc : Cape) (fd : Noun) (reg : Regs) :
    ∃ k, RfRoots fc fd reg.root.jugNoun k (Treap.setNoun (Regs.rootSet fc fd reg)) := by
  have hb : hasByN reg.root.jugNoun fd = some (Treap.has reg.root fd) := hasByN_jug reg.root fd
  unfold Regs.rootSet
  by_cases e : Treap.has reg.root fd = true
  · by_cases a : Ca.all fc = true
    · rw [e, a]
      exact ⟨_, .yes (hb.trans (by rw [e])) a (juGetF_jug reg.root fd)⟩
    · have a' : Ca.all fc = false := by simpa using a
      rw [e, a', ite_eq_right (by simp), fs_empty]
      exact ⟨_, .part (hb.trans (by rw [e])) a'⟩
  · have e' : Treap.has reg.root fd = false := by simpa using e
    rw [e', ite_eq_right (by simp), fs_empty]
    exact ⟨_, .no (hb.trans (by rw [e']))⟩

theorem rfBattsT (fc : Cape) (fd : Noun) (reg : Regs) :
    RfBatts fc fd reg.batt.jugNoun (Treap.setNoun (Regs.battSet fc fd reg)) := by
  unfold Regs.battSet
  obtain ⟨c, d, e⟩ := pullLoop_mk 2 fc fd
  rw [e]
  cases d with
  | atom k => dsimp only; rw [fs_empty]; exact .atom e
  | cell a b =>
    dsimp only
    by_cases hc : Ca.all c = true
    · rw [ite_eq_left hc]
      exact .yes e hc (juGetF_jug reg.batt (C a b))
    · rw [ite_eq_right hc, fs_empty]
      exact .part e (by simpa using hc)

/-- **The ways of `+register-fast`** from the label on, read off the model. -/
theorem rfRegT_of {label : Nat} {dh dt pd name rest : Noun} {pc cc : Cape} {reg : Regs} {r : Bool × Regs}
    (hc : Ca.all cc = true) (hl : labelOf name = some label) (hs : saneTas label = true)
    (h : Regs.registerFast (Sock.mk cc (Noun.cell name (Noun.cell (Noun.cell dh dt) rest))) (Sock.mk pc pd) reg
      = some r) :
    ∃ k, RfRegT reg label (Noun.cell name (Noun.cell (Noun.cell dh dt) rest)) (Noun.cell dh dt) pc pd k r := by
  simp only [Regs.registerFast, hc, hl, hs, Bool.not_true, Bool.false_eq_true, ite_false] at h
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
      · rw [ite_eq_right (by simp [h1, h3])] at h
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
            unfold Regs.child at h
            obtain ⟨past, hq, h⟩ := Option.bind_eq_some_iff.1 h
            rw [ef] at hq h
            simp only [Regs.cands, Option.some.injEq] at hq
            subst hq
            rw [← rfPastT_eq] at h
            obtain ⟨k, hr⟩ := rfRootsT fc fd reg
            refine ⟨k, .child hp h1 h3 e (by simpa using hb) ef hr (rfBattsT fc fd reg) (setUniN_fs _ _) ?_ h⟩
            rw [tapF_fs, listNoun_listN]
            rfl
      · rw [ite_eq_left (by simp [h3])] at h
        cases h; exact ⟨_, .left hp h1 h3⟩
    · rw [ite_eq_left (by simp [h1])] at h
      cases h; exact ⟨_, .low hp h1⟩

/-- **Which way a call of `+register-fast` went** (Hoon 1162 to 1248); the number is the part of the proof
that runs it (the variants `@way0` .. `@way7` of the entry). -/
inductive RfWayT (reg : Regs) : Nat → Sock → Sock → Bool × Regs → Prop where
  | clueVoid (p : Sock) : RfWayT reg 0 Sock.void p (false, reg)
  | prodVoid (c : Cape) (d : Noun) : RfWayT reg 0 (Sock.mk c d) Sock.void (false, reg)
  | cluePart {c pc : Cape} {d pd : Noun} : Ca.all c = false → RfWayT reg 0 (Sock.mk c d) (Sock.mk pc pd) (false, reg)
  | clueAtom {c pc : Cape} {k : Nat} {pd : Noun} : Ca.all c = true →
      RfWayT reg 0 (Sock.mk c (Noun.atom k)) (Sock.mk pc pd) (false, reg)
  | clueShort {c pc : Cape} {n pd : Noun} {k : Nat} : Ca.all c = true →
      RfWayT reg 0 (Sock.mk c (Noun.cell n (Noun.atom k))) (Sock.mk pc pd) (false, reg)
  | dadAtom {c pc : Cape} {n t pd : Noun} {k : Nat} : Ca.all c = true →
      RfWayT reg 0 (Sock.mk c (Noun.cell n (Noun.cell (Noun.atom k) t))) (Sock.mk pc pd) (false, reg)
  | nameHead {c pc : Cape} {x y z dh dt t pd : Noun} : Ca.all c = true →
      RfWayT reg 0 (Sock.mk c (Noun.cell (Noun.cell (Noun.cell x y) z) (Noun.cell (Noun.cell dh dt) t)))
        (Sock.mk pc pd) (false, reg)
  | nameTail {c pc : Cape} {k : Nat} {y z dh dt t pd : Noun} : Ca.all c = true →
      RfWayT reg 0 (Sock.mk c (Noun.cell (Noun.cell (Noun.atom k) (Noun.cell y z)) (Noun.cell (Noun.cell dh dt) t)))
        (Sock.mk pc pd) (false, reg)
  | insane {c pc : Cape} {n dh dt t pd : Noun} {label : Nat} : Ca.all c = true → RfLabel n label →
      saneTas label = false →
      RfWayT reg 1 (Sock.mk c (Noun.cell n (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) (false, reg)
  | reg {c pc : Cape} {n dh dt t pd : Noun} {label k : Nat} {r : Bool × Regs} : Ca.all c = true → RfLabel n label →
      saneTas label = true →
      RfRegT reg label (Noun.cell n (Noun.cell (Noun.cell dh dt) t)) (Noun.cell dh dt) pc pd k r →
      RfWayT reg k (Sock.mk c (Noun.cell n (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) r

theorem rfWayT_of {clue prod : Sock} {reg : Regs} {r : Bool × Regs} (h : Regs.registerFast clue prod reg = some r) :
    ∃ k, RfWayT reg k clue prod r := by
  rcases clue with _ | ⟨cc, cd⟩
  · cases h; exact ⟨_, .clueVoid _⟩
  rcases prod with _ | ⟨pc, pd⟩
  · cases h; exact ⟨_, .prodVoid _ _⟩
  cases hc : Ca.all cc with
  | false => simp only [Regs.registerFast, hc, Bool.not_false, ite_true] at h; cases h; exact ⟨_, .cluePart hc⟩
  | true =>
    rcases cd with k | ⟨n, k | ⟨k | ⟨dh, dt⟩, t⟩⟩
    · simp only [Regs.registerFast, hc, Bool.not_true, Bool.false_eq_true, ite_false] at h; cases h
      exact ⟨_, .clueAtom hc⟩
    · simp only [Regs.registerFast, hc, Bool.not_true, Bool.false_eq_true, ite_false] at h; cases h
      exact ⟨_, .clueShort hc⟩
    · simp only [Regs.registerFast, hc, Bool.not_true, Bool.false_eq_true, ite_false] at h; cases h
      exact ⟨_, .dadAtom hc⟩
    · have key : ∀ label, labelOf n = some label → RfLabel n label →
          ∃ k, RfWayT reg k (Sock.mk cc (Noun.cell n (Noun.cell (Noun.cell dh dt) t))) (Sock.mk pc pd) r := by
        intro label hl hL
        cases hs : saneTas label with
        | false =>
          simp only [Regs.registerFast, hc, hl, hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
            ite_true] at h
          cases h; exact ⟨_, .insane hc hL hs⟩
        | true => obtain ⟨k, hr⟩ := rfRegT_of hc hl hs h; exact ⟨k, .reg hc hL hs hr⟩
      rcases n with a | ⟨a | ⟨x, y⟩, b | ⟨y', z⟩⟩
      · exact key a rfl (.one a)
      · exact key _ rfl (.two a b)
      · simp only [Regs.registerFast, hc, labelOf, Bool.not_true, Bool.false_eq_true, ite_false] at h; cases h
        exact ⟨_, .nameTail hc⟩
      · simp only [Regs.registerFast, hc, labelOf, Bool.not_true, Bool.false_eq_true, ite_false] at h; cases h
        exact ⟨_, .nameHead hc⟩
      · simp only [Regs.registerFast, hc, labelOf, Bool.not_true, Bool.false_eq_true, ite_false] at h; cases h
        exact ⟨_, .nameHead hc⟩

/-- The number is one of eight. -/
theorem rfWayT_split {clue prod : Sock} {reg : Regs} {k : Nat} {r : Bool × Regs} (h : RfWayT reg k clue prod r) :
    RfWayT reg 0 clue prod r ∨ RfWayT reg 1 clue prod r ∨ RfWayT reg 2 clue prod r ∨ RfWayT reg 3 clue prod r ∨
    RfWayT reg 4 clue prod r ∨ RfWayT reg 5 clue prod r ∨ RfWayT reg 6 clue prod r ∨ RfWayT reg 7 clue prod r := by
  have hk : k ≤ 7 := by
    cases h
    case reg hr => cases hr <;> first | decide | (cases ‹RfRoots _ _ _ _ _› <;> decide)
    all_goals decide
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | simp [h]

/-- The cases of `RfWayT` at one number and of what it holds, one goal for each way. -/
macro "rf_waysT " h:ident : tactic => `(tactic|
  (cases $h:ident
   all_goals (try cases ‹RfLabel _ _›)
   all_goals (try cases ‹RfRegT _ _ _ _ _ _ _ _›)
   all_goals (try cases ‹RfRoots _ _ _ _ _›)
   all_goals (try cases ‹RfBatts _ _ _ _›)
   all_goals (try subst_vars)))

end Link
end Formalization
