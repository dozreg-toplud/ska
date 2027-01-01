import proofs.Link.Molds.Regs
import proofs.Total.RegFastTyped

/-!
# The mold `regs` on the typed registrations

The model's type is `Total.Regs` (`proofs/Total/RegFast.lean`): its jugs are typed, a path is a `Total.Pax` and a
template a `Total.Tem`.  This file holds what the generated tables `RegisterTemplate` and `RegisterFast` read of it.

* `putArms_link`, `hasArms_link`: `+put:ju` and `+has:ju` on a jug of paths, the library's typed gates written at
  the encoders by their names (a simp lemma stated at `TKey.enc` does not fire on `p.toNoun`).
* `indexLoopT`, `indexArmsT`: the trap and the gate of `+index-arms` in the shape of the Hoon.  The trap crashes
  on a battery that is an atom, so both are partial; on a cell they return what the model's `Regs.indexArms`
  returns (`indexArmsT_cell`).
* **`registerTemplateT_inv`**: what `Regs.registerTemplate` went through where it returns, as the facts that the
  run of the Nock asks for: the template is opened to its cape and its data there, so the reads and writes of the
  jugs are stated on the nouns (`juHasF`, `juPutF` at the nouns of the typed jugs), and the product by its noun.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon SkaModel.Total SkaModel.Ana SkaModel.Jug SkaModel.Bake Compiler

/-- `regs` by constructor: `[root core batt arms new]`. -/
theorem Regs.toNoun_mk (root batt arms : FinMap Noun (FinMap Pax Unit)) (core : FinMap Pax (FinMap Tem Unit))
    (new : List (Pax × Tem × Noun)) :
    (Total.Regs.mk root core batt arms new).toNoun
      = C root.jugNoun (C core.jugNoun (C batt.jugNoun (C arms.jugNoun (listNoun newNoun new)))) := rfl

/-! ## The jug gates at the named encoders -/

/-- **`+put:ju`** on a jug of paths. -/
theorem putArms_link (lib : Lib) (a : FinMap Noun (FinMap Pax Unit)) (b : Noun) (p : Pax) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C Pill.ju.put.battery (C (C b p.toNoun) (C Pill.ju.battery (C a.jugNoun Pill.layer2))))
      Pill.ju.put.battery = some (Tone.zero (putJu a b p).jugNoun) :=
  putJuT_link lib a b p gul tr

/-- **`+has:ju`** on a jug of paths. -/
theorem hasArms_link (lib : Lib) (a : FinMap Noun (FinMap Pax Unit)) (b : Noun) (p : Pax) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C Pill.ju.has.battery (C (C b p.toNoun) (C Pill.ju.battery (C a.jugNoun Pill.layer2))))
      Pill.ju.has.battery = some (Tone.zero (flag (Treap.has (getJu a b) p))) :=
  hasJuT_link lib a b p gul tr

/-! ## `+index-arms` -/

/-- The loop of `+index-arms` (Hoon 1294 to 1299) in the shape of its trap, which reads the head of the battery
and so crashes on an atom. -/
noncomputable def indexLoopT (pax : Pax) :
    Noun → FinMap Noun (FinMap Pax Unit) → Option (FinMap Noun (FinMap Pax Unit))
  | Noun.atom _, _ => none
  | Noun.cell (Noun.atom k) t, arms => some (putJu arms (C (Noun.atom k) t) pax)
  | Noun.cell (Noun.cell a b) (Noun.atom k), arms =>
    indexLoopT pax (Noun.cell a b) (putJu arms (C (Noun.cell a b) (Noun.atom k)) pax)
  | Noun.cell (Noun.cell a b) (Noun.cell c d), arms =>
    match indexLoopT pax (Noun.cell a b) (putJu arms (C (Noun.cell a b) (Noun.cell c d)) pax) with
    | none => none
    | some a2 => indexLoopT pax (Noun.cell c d) a2

/-- On a cell the trap returns what the model's loop returns. -/
theorem indexLoopT_cell (pax : Pax) (h t : Noun) (arms : FinMap Noun (FinMap Pax Unit)) :
    indexLoopT pax (C h t) arms = some (Regs.indexLoop pax (C h t) arms) := by
  have key : ∀ (n : Noun) (arms : FinMap Noun (FinMap Pax Unit)), IsCellN n →
      indexLoopT pax n arms = some (Regs.indexLoop pax n arms) := by
    intro n
    induction n with
    | atom _ => rintro _ ⟨_, _, e⟩; cases e
    | cell h t ihh iht =>
      intro arms _
      rcases h with k | ⟨a, b⟩
      · simp only [indexLoopT, Regs.indexLoop, C]
      · rcases t with k | ⟨c, d⟩
        · simp only [indexLoopT, Regs.indexLoop, C]
          exact ihh _ ⟨_, _, rfl⟩
        · simp only [indexLoopT, Regs.indexLoop, C]
          rw [ihh _ ⟨_, _, rfl⟩]
          exact iht _ ⟨_, _, rfl⟩
  exact key _ arms ⟨h, t, rfl⟩

/-- `+index-arms` (Hoon 1290) over the trap. -/
noncomputable def indexArmsT (batt : Noun) (pax : Pax) (arms : FinMap Noun (FinMap Pax Unit)) :
    Option (FinMap Noun (FinMap Pax Unit)) :=
  if Treap.has (getJu arms batt) pax then some arms else indexLoopT pax batt arms

theorem indexArmsT_cell (bh bt : Noun) (pax : Pax) (arms : FinMap Noun (FinMap Pax Unit)) :
    indexArmsT (C bh bt) pax arms = some (Regs.indexArms (C bh bt) pax arms) := by
  unfold indexArmsT Regs.indexArms
  split
  · rfl
  · exact indexLoopT_cell pax bh bt arms

/-! ## `+register-template` -/

/-- What `Regs.registerTemplate` went through where it returns: the normalized template, the answer of `+has:ju`,
the battery (known, a cell), the two writes that every registration makes and the one that its path chooses. -/
theorem registerTemplateT_inv {pax : Pax} {clue : Noun} {tem : Sock} {reg r : Regs}
    (h : Regs.registerTemplate pax tem clue reg = some r) :
    ∃ c d nc nd, tem = Sock.mk c d ∧ normTrap (Sock.mk c d) = some (Sock.mk nc nd) ∧
      ((juHasF mugF pax.toNoun (C nc.toNoun nd) reg.core.jugNoun = some true ∧ r = reg) ∨
       (juHasF mugF pax.toNoun (C nc.toNoun nd) reg.core.jugNoun = some false ∧
        ∃ (bh bt e : Noun) (core : FinMap Pax (FinMap Tem Unit)) (arms : FinMap Noun (FinMap Pax Unit)),
          nd = Noun.cell (Noun.cell bh bt) e ∧
          (nc = Cape.yes ∨ ∃ bc t, nc = Cape.cell bc t ∧ Ca.all bc = true) ∧
          juPutF mugF pax.toNoun (C nc.toNoun nd) reg.core.jugNoun = some core.jugNoun ∧
          indexArmsT (C bh bt) pax reg.arms = some arms ∧
          ((∃ (ph : Nat) (root : FinMap Noun (FinMap Pax Unit)), pax = ⟨ph, []⟩ ∧ Ca.all nc = true ∧
              juPutF mugF nd pax.toNoun reg.root.jugNoun = some root.jugNoun ∧
              r.toNoun = C root.jugNoun (C core.jugNoun (C reg.batt.jugNoun (C arms.jugNoun
                (C (C pax.toNoun (C (C nc.toNoun nd) clue)) (listNoun newNoun reg.new)))))) ∨
           (∃ (ph p1 : Nat) (pt : List Nat) (b' : FinMap Noun (FinMap Pax Unit)), pax = ⟨ph, p1 :: pt⟩ ∧
              juPutF mugF (C bh bt) pax.toNoun reg.batt.jugNoun = some b'.jugNoun ∧
              r.toNoun = C reg.root.jugNoun (C core.jugNoun (C b'.jugNoun (C arms.jugNoun
                (C (C pax.toNoun (C (C nc.toNoun nd) clue)) (listNoun newNoun reg.new))))))))) := by
  cases tem with
  | void => cases h
  | mk c d =>
    simp only [Regs.registerTemplate, Option.bind_eq_some_iff] at h
    obtain ⟨⟨nc, nd⟩, hn, t, ht, h⟩ := h
    have et := Tem.ofSock?_some ht
    obtain ⟨tv, tp⟩ := t
    dsimp only at et hn
    subst et
    refine ⟨c, d, nc, nd, rfl, by rw [normTrap_mk, hn]; rfl, ?_⟩
    have hh : juHasF mugF pax.toNoun (C nc.toNoun nd) reg.core.jugNoun
        = some (Treap.has (getJu reg.core pax) (⟨Sock.mk nc nd, tp⟩ : Tem)) :=
      juHasF_jug reg.core pax ⟨Sock.mk nc nd, tp⟩
    unfold Regs.tem at h
    by_cases e : Treap.has (getJu reg.core pax) (⟨Sock.mk nc nd, tp⟩ : Tem) = true
    · rw [ite_eq_left e] at h
      exact .inl ⟨by rw [hh, e], by cases h; rfl⟩
    · rw [ite_eq_right e] at h
      refine .inr ⟨by rw [hh]; simpa using e, ?_⟩
      dsimp only at h
      split at h
      case h_2 => cases h
      case h_1 bc bh bt hb =>
        split at h
        · cases h
        rename_i ha
        have ha : Ca.all bc = true := by simpa using ha
        obtain ⟨e', rfl, hc⟩ : ∃ e', nd = Noun.cell (Noun.cell bh bt) e' ∧
            (nc = Cape.yes ∨ ∃ bc t, nc = Cape.cell bc t ∧ Ca.all bc = true) := by
          cases nc <;> cases nd <;> simp_all [So.hed, Sock.dunno, Ca.all]
        have h1 : juPutF mugF pax.toNoun (C nc.toNoun (Noun.cell (Noun.cell bh bt) e')) reg.core.jugNoun
            = some (putJu reg.core pax ⟨Sock.mk nc (Noun.cell (Noun.cell bh bt) e'), tp⟩).jugNoun :=
          juPutF_jug reg.core pax ⟨Sock.mk nc (Noun.cell (Noun.cell bh bt) e'), tp⟩
        refine ⟨bh, bt, e', _, _, rfl, hc, h1, indexArmsT_cell bh bt pax reg.arms, ?_⟩
        unfold Regs.put at h
        obtain ⟨ph, pt⟩ := pax
        cases pt with
        | nil =>
          simp only [List.isEmpty_nil, ite_true, Tem.cape_mk, Tem.data_mk] at h
          by_cases hal : Ca.all nc = true
          · simp only [hal, Bool.not_true, Bool.false_eq_true, ite_false] at h
            cases h
            exact .inl ⟨ph, _, rfl, hal, juPutF_jug reg.root _ (⟨ph, []⟩ : Pax), rfl⟩
          · simp [hal] at h
        | cons p1 pt =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
          cases h
          exact .inr ⟨ph, p1, pt, _, rfl, juPutF_jug reg.batt (C bh bt) (⟨ph, p1 :: pt⟩ : Pax), rfl⟩

end Link
end Formalization
