import lemmas.Total.ScanArmRet
import lemmas.Total.RegFastRet
import lemmas.Link.State.PokeArm
import lemmas.Link.State.Jug
import lemmas.Hoon.Basic

/-!
# The registrations after the analysis of a poke: `new.regs` is a list of triples (track ANA, run two, 2026-12-24)

The tail of `+ska-poke` reads `new.regs` twice (Hoon 1913, 1934):

    (turn new.regs |=([p=path s=sock *] [p s]))        ::  push 10, `new-cores`
    (flop new.regs)                                     ::  the product

The gate of the `turn` crashes on an element that is no `[p [s c]]`, and `+flop` crashes on a noun that does not
end in `~`.  The model reads the same noun with total functions (`Jug.newPairs`, `Total.flopN`).  Here is the fact
that makes the two agree, as a theorem about the model: `+register-fast` only conses `[pax [tem clue]]` onto
`new` (`Total.regPut`, Hoon 1225), and the analysis of a poke starts from `new = ~` (`XN.fresh`, Hoon 1819), so

* `NewTri`: a noun that is a list of triples;
* `registerFastN_tri`: `+register-fast` keeps `NewTri` of `new`;
* **`tri_ana`**: the registrations that `Ana.skaPoke` returns, from those of a state with the invariant with `new`
  emptied, have `RGN` and `NewTri` of `new` (`Total.skaPoke_rg` at the conjunction);
* `newTri_list`, `flopN_list`, `newPairs_list`: what `NewTri` gives the Nock: the noun is `listN l`, `flopN` of it
  is `listN l.reverse`, and the pairs of `newPairs` are those the gate of the `turn` reads.

Nothing here reads any Nock.  No condition on the state beyond `InvP st`.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option autoImplicit false

open Nock Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Jug SkaModel.Frame
open Formalization.SkaModel.Comp (LibAt)
open Formalization.SkaModel.Glue (libP)

/-- The library of the section is the pill's, in this file only (as in `Link/State/FastCrash.lean`). -/
local instance libAtRR : LibAt libP := ⟨⟩

/-- A list of triples `[pax [tem clue]]`. -/
def NewTri : Noun → Prop
  | Noun.atom a => a = 0
  | Noun.cell (Noun.cell _ (Noun.cell _ _)) t => NewTri t
  | Noun.cell _ _ => False

theorem newTri_cons (pax tem clue t : Noun) : NewTri (C (C pax (C tem clue)) t) ↔ NewTri t := by
  simp only [NewTri]

theorem newTri_nil : NewTri (A 0) := by
  simp only [NewTri]

/-! ## `+register-fast` keeps it -/

theorem regPut_tri {reg r : Regs} {pax nd batt clue : Noun} {nc : Cape} (hn : NewTri reg.new)
    (h : regPut pax nc nd batt clue reg = some r) : NewTri r.new := by
  unfold regPut at h
  obtain ⟨core, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨arms, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h
    · cases h
    · obtain ⟨root, -, e⟩ := Option.map_eq_some_iff.mp h
      subst e
      exact (newTri_cons _ _ _ _).mpr hn
  · obtain ⟨batt', -, e⟩ := Option.map_eq_some_iff.mp h
    subst e
    exact (newTri_cons _ _ _ _).mpr hn

theorem registerTemplateN_tri {reg r : Regs} {pax clue : Noun} {tem : Sock} (hn : NewTri reg.new)
    (h : registerTemplateN pax tem clue reg = some r) : NewTri r.new := by
  unfold registerTemplateN at h
  split at h
  · cases h
  · obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
    unfold regTem at h
    obtain ⟨has, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact hn
    · split at h
      · split at h
        · cases h
        · exact regPut_tri hn h
      · cases h

theorem rfPast_tri (label : Nat) (fore : Sock) (b : Noun) (axis : Nat) (clue : Noun) {reg : Regs}
    (hn : NewTri reg.new) :
    ∀ (past : Noun) (q : Bool × Regs), rfPast label fore b axis clue reg past = some q → NewTri q.2.new
  | Noun.atom _, q, h => by
    simp only [rfPast, Option.some.injEq] at h
    subst h
    exact hn
  | Noun.cell p t, q, h => by
    unfold rfPast at h
    obtain ⟨set, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨socks, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases m with
    | none => exact rfPast_tri label fore b axis clue hn t q h
    | some tem =>
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
      subst e
      exact registerTemplateN_tri hn hr

/-- **`+register-fast` keeps `new` a list of triples**, whatever its products. -/
theorem registerFastN_tri {reg : Regs} (hn : NewTri reg.new) (clue prod : Sock) {p : Bool × Regs}
    (h : registerFastN clue prod reg = some p) : NewTri p.2.new := by
  unfold registerFastN at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact hn)
    | (unfold rfRoot at h
       obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
       subst e
       exact registerTemplateN_tri hn hr)
    | (unfold rfChild at h
       obtain ⟨past, -, h⟩ := Option.bind_eq_some_iff.mp h
       exact rfPast_tri _ _ _ _ _ hn past p h)

/-- The invariant of the registrations with the shape of `new`. -/
def RGT (r : Regs) : Prop := RGN r ∧ NewTri r.new

theorem fastKeep_tri {env : Env Regs} (he : env.registerFast = registerFastN) : FastKeep env RGT := by
  intro h f r p hR hp
  rw [he] at hp
  exact ⟨registerFastN_keep hR.1 h f hp, registerFastN_tri hR.2 h f hp⟩

/-- `InvP` gives `RGN` of the registrations of the state. -/
theorem rgn_st {st : SX} (hI : InvP st) : RGN st.jets.reg :=
  (hI.1.1.at (A 0)).n.inv.inv.inv.scan.rg

/-- **The registrations after the analysis of a poke**: `RGN`, and `new` a list of triples. -/
theorem tri_ana {st : SX} (hI : InvP st) {env : Env Regs} (he : env.registerFast = registerFastN) {n : Nat}
    {root : Ident} {ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs}
    (hra : Ana.skaPoke env n root st.long.memo (XN.fresh st.jets.reg) = some ra) :
    RGN ra.2.2.2.2 ∧ NewTri ra.2.2.2.2.new :=
  skaPoke_rg (RG := RGT) (fastKeep_tri he) ⟨regsOK_N.fresh _ (rgn_st hI), newTri_nil⟩ hra

/-! ## What a list of triples gives the Nock -/

/-- The elements of a list of triples. -/
def triList : Noun → List Noun
  | Noun.cell x t => x :: triList t
  | Noun.atom _ => []

/-- The pair `[p s]` that the gate of the `turn` of `new-cores` reads of an element; a crash on another noun. -/
def triPair : Noun → Option Noun
  | Noun.cell p (Noun.cell s _) => some (C p s)
  | _ => none

theorem newTri_list : ∀ (n : Noun), NewTri n → n = listN (triList n)
  | Noun.atom a, h => by
    simp only [NewTri] at h
    subst h
    rfl
  | Noun.cell (Noun.cell p (Noun.cell s c)) t, h => by
    simp only [NewTri] at h
    have ih := newTri_list t h
    show C (C p (C s c)) t = C (C p (C s c)) (listN (triList t))
    rw [← ih]
  | Noun.cell (Noun.atom _) _, h => by simp only [NewTri] at h
  | Noun.cell (Noun.cell _ (Noun.atom _)) _, h => by simp only [NewTri] at h

theorem flopN_append : ∀ (l : List Noun) (acc : List Noun), flopN (listN l) (listN acc) = listN (l.reverse ++ acc)
  | [], acc => rfl
  | x :: l, acc => by
    show flopN (listN l) (listN (x :: acc)) = _
    rw [flopN_append l (x :: acc)]
    simp

/-- `(flop new.regs)` of the model on a list of triples is the reversed list. -/
theorem flopN_list (n : Noun) (h : NewTri n) : flopN n (A 0) = listN (triList n).reverse := by
  have e := flopN_append (triList n) []
  rw [← newTri_list n h] at e
  simpa using e

/-- The pairs the model reads of a list of triples are those of the gate of the `turn`. -/
theorem newPairs_list : ∀ (n : Noun), NewTri n →
    (triList n).mapM triPair = some ((newPairs n).map fun p => C p.1 p.2)
  | Noun.atom a, _ => rfl
  | Noun.cell (Noun.cell p (Noun.cell s c)) t, h => by
    simp only [NewTri] at h
    have ih := newPairs_list t h
    simp only [triList, newPairs, List.mapM_cons, triPair, ih, List.map_cons]
    rfl
  | Noun.cell (Noun.atom _) _, h => by simp only [NewTri] at h
  | Noun.cell (Noun.cell _ (Noun.atom _)) _, h => by simp only [NewTri] at h

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.registerFastN_tri
#print axioms Formalization.Compiler.AnaR.tri_ana
#print axioms Formalization.Compiler.AnaR.flopN_list
#print axioms Formalization.Compiler.AnaR.newPairs_list
