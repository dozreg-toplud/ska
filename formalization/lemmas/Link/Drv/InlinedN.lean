import lemmas.Link.Drv.InlOrder
import lemmas.Link.Drv.NockSide

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+inlined` as the Nock computes it: the nomm WITH the cache (track DRV, run three)

The arm `+inlined` (Hoon 3323 to 3413) returns `[nomm comp-cache]`.  The models before this file give one half
each: `inlinedM` (`lemmas/Total/Inlined.lean`) the nomm, computed from the code table with no read of `inl.cache`;
`inlEnter` / `inlEnterO` (`lemmas/Total/InstanceX.lean`, `InlKeys.lean`) the map `inl.cache`, with the TABLE's
nomm written at a bell.  Neither is the function of the Nock: at a bell with an entry in `inl.cache` the arm
answers with the entry (3332), whatever the code table says (helper k12's input: `inl.cache = {b -> [%1 0]}`,
code of `b` = `[%1 1]`; the Nock answers `[%1 0]`, `inlinedM` answers `[%1 1]`).

`inlinedN` is the function that follows the Nock, on the cache of the poke model:

* the hit at 3332 hands the entry and the cache back;
* else the walk over the nomm of `b`, the cache threaded through it in the Hoon's order (`=^`), and at a `%2`
  with a callee `c` that passes the pure test of 3358 (no memo key, `+safe-fol-fol` of the ORIGINAL `q`, not a
  hot jet): the class of `c` READ in `sccs.cache` (the model is `+scc-of` at a hit, 3268: `none` at a miss,
  where the Hoon runs `+tarjan` and edits `sccs.cache`; in the compile on demand every bell reached has its
  class since the `+scc-of` of the root), the tests `?=([* ~ ~] s)` and "does not call itself" (3362, 3363), the
  arm itself at `c` on the cache so far (3364), `+nomm-size` against `inline-max` (3365);
* the write of the walk's nomm at `b` into the `inl.cache` the walk leaves (3338).

The arm does not read `nary.cache`, `mono.cache`, `sure.cache`; `inlinedN` hands them back as they were.  It
takes the three things the Nock reads of `long-ska` and `jets-hot` as functions: `code` (`nomm:(~(got by
code.long-ska) b)`), `hot` (the gate of 3334), `calls` (`(~(gut by calls.long-ska) c ~)`).  `inlinedX L` is the
instance at the state of the bridge (`jets-hot` is `~` there: `stNoun_longSka`, so the gate `hot` is `|`).

**`inlinedN_spec`**: where the model of the nomm returns (`inlinedM T S n b = some m`), the Nock's function
returns THAT nomm, and the cache with nothing changed but `inl`, which is what `inlEnterO` leaves:

  `inlinedN code hot calls n b (setInl c I) = some (m, setInl c J)`,  `inlEnterO T S n I b = some J`,

under: `InlTab T I` (every entry of `inl.cache` is the table's nomm of its bell), `hT` (the table's nomm of a bell
is what the model computes at it, at the fuels in use), `hsc` (at every bell the walk can reach, `sccs.cache` has
the class and it is the class `S` gives).  `InlTab T J` is handed on, so the statement composes over the members
of a class and over the classes of a run.  **`inlinedX_spec`**: the same at the table `tabX` of the state under
TOT's invariant `InlInv` (`lemmas/Total/InlCache.lean`), where `hT` is a theorem (`tabX_eq`, `inlinedM_mono`).

Written refutation attempts (hand-built values) before the statement over all caches:

1. k12's input above.  `InlTab` gives `T.inl b = some [%1 0]`, `hT` gives `T.inl b = some [%1 1]`: the hypotheses
   exclude it.  (At the state: `InlInv` says the entry is `inlinedM`'s nomm, so the input is no state of the poke.)
2. A callee `x` reached twice from `b` (two `%2` sites).  The first entry writes `x`; the second is a hit, the
   Nock answers with the entry, the model with `inlinedM .. x`.  One nomm: the entry written is the walk's nomm,
   which is `T.inl x` by `hT` (so `InlTab` holds of the map between the two sites), and the model's nomm is
   `T.inl x` by `hT` again.  `inlEnterO` returns its map unchanged at the second site.  Agrees.
3. A callee whose class is not in `sccs.cache`: `inlinedN` is `none`, `inlEnterO` returns.  Refutes the statement
   without `hsc`; so `hsc` is a hypothesis.  A class in `sccs.cache` that differs from `S`'s (stored `{x y}`, `S`
   gives `[x]`): the Nock keeps the call, the model inlines.  Excluded by the second half of `hsc`.
4. A callee alone in its class that calls itself: both sides keep the call (3363, `inlCand`).  Agrees.
5. A bell with an entry and a fuel too small for the model: the premise `inlinedM T S n b = some m` fails;
   nothing is said.  (The statement is one-way, as every link is.)

Who pays the hypotheses in the closing induction: **`inlinedX_closing`**.  Within the compile of one root `func`
(`closingX_drv`: `hS : SccsOK L.code c.sccs`, `hscc`, `hkey : Treap.get c.sccs func = some scc`, `hcov`, `hin`,
`hinl : InlInv ..`), `K` is "reached from `func` by calls"; `hsc` is `sccsHitX` (`NockSide.lean`), `hcl` is
`CallsCover`.  So `hsc` is no new hypothesis.  `InlTab` at the cache the compile starts with is `inlTab_tabX`, and a
step keeps it (`StepQ.inlTab`): it rides beside `StepQ`.

`inlinedStep` is the body of the gate once, with the recursion `rec` abstract, and **`inlinedN_link`** closes the
recursion: a statement about the arm that holds of `inlinedStep .. rec` whenever it holds of `rec` holds of
`inlinedN` at every depth.  The two script entries (the gate with `inlinedStep`, its trap `^1` with `inlWalkN`,
both with `rec` abstract) are handed to helper k12 (`S/drv/FOR-K12-INLINED.md`).

NOT here: the Nock's side (the link of `s6/inlined/$` and of its trap `^1`; the gate `^0` is `hot`), and the use
in `BodyLink` (the first call of `member`, Hoon 3506).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## The function -/

/-- `?=([* ~ ~] s)` (Hoon 3362) on the list of the members: one member. -/
def oneL : List Bell → Bool
  | [_] => true
  | _ => false

/-- `?=([* ~ ~] s)` (Hoon 3362) on a set of bells. -/
def oneB (s : M Bell Unit) : Bool := oneL (tapKeys s)

/-- The cache with another `inl.cache`. -/
def setInl (c : PokeM.Cache M TM (CRX M)) (J : M Bell Nomm) : PokeM.Cache M TM (CRX M) :=
  { c with rest := { c.rest with inl := J } }

theorem setInl_sccs (c : PokeM.Cache M TM (CRX M)) (J : M Bell Nomm) : (setInl c J).sccs = c.sccs := rfl

theorem setInl_inl (c : PokeM.Cache M TM (CRX M)) (J : M Bell Nomm) : (setInl c J).rest.inl = J := rfl

theorem setInl_setInl (c : PokeM.Cache M TM (CRX M)) (J J' : M Bell Nomm) :
    setInl (setInl c J) J' = setInl c J' := rfl

theorem setInl_self (c : PokeM.Cache M TM (CRX M)) : setInl c c.rest.inl = c := rfl

/-- **The walk of `+inlined` with the cache** (Hoon 3343 to 3413), the cache threaded in the Hoon's order;
`rec c` is `inlined-loop(b c, cache cache)`. -/
def inlWalkN (hot : Bell → Bool) (calls : Bell → List Bell)
    (rec : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))) :
    Nomm → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))
  | Nomm.cons p q, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d => (Nomm.cons a.1 d.1, d.2)
  | Nomm.n0 a, c => some (Nomm.n0 a, c)
  | Nomm.n1 x, c => some (Nomm.n1 x, c)
  | Nomm.n2 p q info, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).bind fun d =>
      match info with
      | Option.none => some (Nomm.n2 a.1 d.1 Option.none, d.2)
      | some (cb, k) =>
        if (k.isNone && safeFolFol q && !hot cb) = true then
          (Treap.get d.2.sccs cb).bind fun s =>
            if (oneB s && !((calls cb).contains cb)) = true then
              (rec cb d.2).map fun m =>
                (if inlineMax < nommSize m.1 then Nomm.n2 a.1 d.1 (some (cb, k)) else Nomm.n7 a.1 m.1, m.2)
            else some (Nomm.n2 a.1 d.1 (some (cb, k)), d.2)
        else some (Nomm.n2 a.1 d.1 (some (cb, k)), d.2)
  | Nomm.n3 p, c => (inlWalkN hot calls rec p c).map fun a => (Nomm.n3 a.1, a.2)
  | Nomm.n4 p, c => (inlWalkN hot calls rec p c).map fun a => (Nomm.n4 a.1, a.2)
  | Nomm.n5 p q, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d => (Nomm.n5 a.1 d.1, d.2)
  | Nomm.n6 p q r, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).bind fun d =>
      (inlWalkN hot calls rec r d.2).map fun e => (Nomm.n6 a.1 d.1 e.1, e.2)
  | Nomm.n7 p q, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d => (Nomm.n7 a.1 d.1, d.2)
  | Nomm.n10 ax v q, c =>
    (inlWalkN hot calls rec v c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d =>
      (Nomm.n10 ax a.1 d.1, d.2)
  | Nomm.n11s tag q body, c => (inlWalkN hot calls rec q c).map fun d => (Nomm.n11s tag d.1 body, d.2)
  | Nomm.n11d tag h q body, c =>
    (inlWalkN hot calls rec h c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d =>
      (Nomm.n11d tag a.1 d.1 body, d.2)
  | Nomm.n12 p q, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d => (Nomm.n12 a.1 d.1, d.2)
  | Nomm.mean p b q body k, c =>
    (inlWalkN hot calls rec p c).bind fun a => (inlWalkN hot calls rec q a.2).map fun d =>
      (Nomm.mean a.1 b d.1 body k, d.2)

/-- **The body of the gate of `+inlined`, once** (Hoon 3332 to 3342): the hit of `inl.cache`, else the walk over
the nomm of `b` and the write of its nomm at `b`; `rec` is the arm at a callee. -/
def inlinedStep (code : Bell → Option Nomm) (hot : Bell → Bool) (calls : Bell → List Bell)
    (rec : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))) (b : Bell)
    (c : PokeM.Cache M TM (CRX M)) : Option (Nomm × PokeM.Cache M TM (CRX M)) :=
  match Treap.get c.rest.inl b with
  | some nm => some (nm, c)
  | Option.none =>
    (code b).bind fun nm => (inlWalkN hot calls rec nm c).map fun r =>
      (r.1, setInl r.2 (Treap.put r.2.rest.inl b r.1))

/-- **`+inlined` as the Nock computes it** (Hoon 3323 to 3413), at most `n` deep through the callees: the nomm
and the cache.  `code b` is `nomm:(~(got by code.long-ska) b)`, `hot` the gate of 3334, `calls c` the members of
`(~(gut by calls.long-ska) c ~)`. -/
def inlinedN (code : Bell → Option Nomm) (hot : Bell → Bool) (calls : Bell → List Bell) :
    Nat → Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))
  | 0, _, _ => Option.none
  | n + 1, b, c => inlinedStep code hot calls (inlinedN code hot calls n) b c

theorem inlinedN_succ (code : Bell → Option Nomm) (hot : Bell → Bool) (calls : Bell → List Bell) (n : Nat)
    (b : Bell) (c : PokeM.Cache M TM (CRX M)) :
    inlinedN code hot calls (n + 1) b c = inlinedStep code hot calls (inlinedN code hot calls n) b c := rfl

/-- **The recursion of the arm through its callees, closed**: a statement `N` about the arm that holds of one
body (`inlinedStep`) whenever it holds of the recursion handed to it holds of `inlinedN` at every depth.  (`N b c
r`: "the Nock of the gate on `b` and the cache `c` returns `r`"; the hypothesis is the two script entries, of
the gate and of its trap, with `rec` abstract.) -/
theorem inlinedN_link {code : Bell → Option Nomm} {hot : Bell → Bool} {calls : Bell → List Bell}
    (N : Bell → PokeM.Cache M TM (CRX M) → Nomm × PokeM.Cache M TM (CRX M) → Prop)
    (hstep : ∀ rec : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M)),
      (∀ cb c1 r1, rec cb c1 = some r1 → N cb c1 r1) →
      ∀ b c r, inlinedStep code hot calls rec b c = some r → N b c r) :
    ∀ (n : Nat) (b : Bell) (c : PokeM.Cache M TM (CRX M)) (r : Nomm × PokeM.Cache M TM (CRX M)),
      inlinedN code hot calls n b c = some r → N b c r
  | 0, b, c, r, h => by
    rw [inlinedN] at h
    cases h
  | n + 1, b, c, r, h =>
    hstep (inlinedN code hot calls n) (fun cb c1 r1 h1 => inlinedN_link N hstep n cb c1 r1 h1) b c r h

/-- **`+inlined` at the state of the bridge**: the code and the calls of `long-ska`, no hot jet (`jets-hot` is
`~` in the state of the bridge). -/
def inlinedX (L : LongB M) : Nat → Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M)) :=
  inlinedN (realOf L.code) (fun _ => false)
    (fun b => ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD [])

/-! ## The equation -/

/-- Every entry of `inl.cache` is the table's nomm of its bell. -/
def InlTab (T : Drv.Tab) (I : M Bell Nomm) : Prop := ∀ x m, Treap.get I x = some m → T.inl x = some m

theorem foldlM_app {α β : Type} (f : α → β → Option α) (l l' : List β) (a a1 a2 : α)
    (h1 : l.foldlM f a = some a1) (h2 : l'.foldlM f a1 = some a2) : (l ++ l').foldlM f a = some a2 := by
  rw [List.foldlM_append, h1]
  exact h2

theorem cold_eq {α : Type} (o : Option α) : (!o.isSome) = o.isNone := by
  cases o <;> rfl

theorem inlCand_eq (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c : Bell) :
    inlCand T S c = ((T.hot c).isNone && oneL (S c).1 && !((T.calls c).contains c)) := by
  unfold inlCand
  generalize (S c).1 = l
  cases l with
  | nil => rfl
  | cons a l => cases l <;> rfl

section Spec

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {K : Bell → Prop}
  {code : Bell → Option Nomm} {hot : Bell → Bool} {calls : Bell → List Bell}

/-- **The walk**: where the model's walk returns, the Nock's walk returns its nomm, with the cache that the
entries at `inlKids` leave. -/
theorem inlWalkN_spec (hhot : ∀ x, hot x = (T.hot x).isSome) (hcalls : ∀ x, calls x = T.calls x) {n : Nat}
    (c : PokeM.Cache M TM (CRX M))
    (hsc : ∀ x, K x → ∃ s, Treap.get c.sccs x = some s ∧ (S x).1 = tapKeys s)
    (hrec : ∀ x, K x → ∀ (I : M Bell Nomm) (m : Nomm), InlTab T I → inlinedM T S n x = some m →
      ∃ J, inlinedN code hot calls n x (setInl c I) = some (m, setInl c J) ∧ inlEnterO T S n I x = some J ∧
        InlTab T J) :
    ∀ (nm r : Nomm) (I : M Bell Nomm), (∀ x, x ∈ infoB nm → K x) → InlTab T I →
      inlWalk T S (inlinedM T S n) nm = some r →
      ∃ J, inlWalkN hot calls (inlinedN code hot calls n) nm (setInl c I) = some (r, setInl c J) ∧
        (inlKids T S nm).foldlM (inlEnterO T S n) I = some J ∧ InlTab T J := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S p ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2
  | n0 a =>
    intro r I hK hI h
    simp only [inlWalk] at h
    cases h
    exact ⟨I, rfl, rfl, hI⟩
  | n1 x =>
    intro r I hK hI h
    simp only [inlWalk] at h
    cases h
    exact ⟨I, rfl, rfl, hI⟩
  | n2 p q info ihp ihq =>
    intro r I hK hI h
    cases info with
    | none =>
      simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      cases h
      obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
      obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
      refine ⟨J2, ?_, ?_, i2⟩
      · simp only [inlWalkN, w1, Option.bind_some, w2]
      · show (inlKids T S p ++ inlKids T S q ++ []).foldlM (inlEnterO T S n) I = some J2
        exact foldlM_app _ _ _ _ _ _ (foldlM_app _ _ _ _ _ _ f1 f2) rfl
    | some ck =>
      obtain ⟨cb, k⟩ := ck
      simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      have hKc : K cb := hK cb (by simp [infoB])
      obtain ⟨J1, w1, f1, i1⟩ :=
        ihp a I (fun x hx => hK x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hI ha
      obtain ⟨J2, w2, f2, i2⟩ :=
        ihq d J1 (fun x hx => hK x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) i1 hd
      obtain ⟨s, hs, hSs⟩ := hsc cb hKc
      by_cases ht : inlTry T S q cb k = true
      · rw [if_pos ht] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨J3, w3, f3, i3⟩ := hrec cb hKc J2 m i2 hm
        have ht' := ht
        unfold inlTry at ht'
        rw [inlCand_eq, hSs] at ht'
        simp only [Bool.and_eq_true] at ht'
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := ht'
        have c1 : (k.isNone && safeFolFol q && !hot cb) = true := by
          rw [hhot, cold_eq, h1, h2, h3]
          rfl
        have c2 : (oneB s && !((calls cb).contains cb)) = true := by
          rw [hcalls, show oneB s = oneL (tapKeys s) from rfl, h4, h5]
          rfl
        refine ⟨J3, ?_, ?_, i3⟩
        · simp only [inlWalkN, w1, Option.bind_some, w2, if_pos c1, setInl_sccs, hs, if_pos c2, w3,
            Option.map_some]
        · show (inlKids T S p ++ inlKids T S q ++ (if inlTry T S q cb k = true then [cb] else [])).foldlM
            (inlEnterO T S n) I = some J3
          rw [if_pos ht]
          refine foldlM_app _ _ _ _ _ _ (foldlM_app _ _ _ _ _ _ f1 f2) ?_
          rw [List.foldlM_cons, f3]
          rfl
      · rw [if_neg ht] at h
        cases h
        refine ⟨J2, ?_, ?_, i2⟩
        · simp only [inlWalkN, w1, Option.bind_some, w2, setInl_sccs, hs]
          by_cases c1 : (k.isNone && safeFolFol q && !hot cb) = true
          · rw [if_pos c1]
            have c2 : ¬ (oneB s && !((calls cb).contains cb)) = true := by
              intro c2
              apply ht
              unfold inlTry
              rw [inlCand_eq, hSs]
              rw [hhot, cold_eq] at c1
              rw [hcalls] at c2
              simp only [Bool.and_eq_true] at c1 c2 ⊢
              exact ⟨c1.1, ⟨c1.2, c2.1⟩, c2.2⟩
            rw [if_neg c2]
          · rw [if_neg c1]
        · show (inlKids T S p ++ inlKids T S q ++ (if inlTry T S q cb k = true then [cb] else [])).foldlM
            (inlEnterO T S n) I = some J2
          rw [if_neg ht]
          exact foldlM_app _ _ _ _ _ _ (foldlM_app _ _ _ _ _ _ f1 f2) rfl
  | n3 p ihp =>
    intro r I hK hI h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I hK hI ha
    refine ⟨J1, ?_, f1, i1⟩
    simp only [inlWalkN, w1, Option.map_some]
  | n4 p ihp =>
    intro r I hK hI h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I hK hI ha
    refine ⟨J1, ?_, f1, i1⟩
    simp only [inlWalkN, w1, Option.map_some]
  | n5 p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S p ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2
  | n6 p q t ihp ihq iht =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ :=
      ihq d J1 (fun x hx => hK x (List.mem_append_right _ (List.mem_append_left _ hx))) i1 hd
    obtain ⟨J3, w3, f3, i3⟩ :=
      iht e J2 (fun x hx => hK x (List.mem_append_right _ (List.mem_append_right _ hx))) i2 he
    refine ⟨J3, ?_, ?_, i3⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, w3, Option.map_some]
    · show (inlKids T S p ++ inlKids T S q ++ inlKids T S t).foldlM (inlEnterO T S n) I = some J3
      exact foldlM_app _ _ _ _ _ _ (foldlM_app _ _ _ _ _ _ f1 f2) f3
  | n7 p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S p ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2
  | n10 ax v q ihv ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihv a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S v ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2
  | n11s tag q body ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihq a I hK hI ha
    refine ⟨J1, ?_, f1, i1⟩
    simp only [inlWalkN, w1, Option.map_some]
  | n11d tag hh q body ihh ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihh a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S hh ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2
  | n12 p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S p ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2
  | mean p b q body k ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, f1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, f2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, ?_, i2⟩
    · simp only [inlWalkN, w1, Option.bind_some, w2, Option.map_some]
    · show (inlKids T S p ++ inlKids T S q).foldlM (inlEnterO T S n) I = some J2
      exact foldlM_app _ _ _ _ _ _ f1 f2

/-- **`+inlined` as the Nock computes it is the model's nomm with the cache `inlEnterO` leaves**, at the fuels up
to `n0`: `K` holds of the bells the walk reaches (closed under the direct callees of the code), `sccs.cache` has
the class of each and it is `S`'s, the table's nomm of a bell is what the model computes at it, and every entry of
`inl.cache` is the table's nomm.  Nothing of the cache moves but `inl`, and its entries stay the table's. -/
theorem inlinedN_spec (hcode : ∀ x, code x = T.code x) (hhot : ∀ x, hot x = (T.hot x).isSome)
    (hcalls : ∀ x, calls x = T.calls x) (c : PokeM.Cache M TM (CRX M))
    (hcl : ∀ b m, K b → T.code b = some m → ∀ x, x ∈ infoB m → K x)
    (hsc : ∀ x, K x → ∃ s, Treap.get c.sccs x = some s ∧ (S x).1 = tapKeys s) (n0 : Nat)
    (hT : ∀ k x m, k ≤ n0 → inlinedM T S k x = some m → T.inl x = some m) :
    ∀ (n : Nat) (b : Bell), n ≤ n0 → K b → ∀ (I : M Bell Nomm) (m : Nomm), InlTab T I →
      inlinedM T S n b = some m →
      ∃ J, inlinedN code hot calls n b (setInl c I) = some (m, setInl c J) ∧ inlEnterO T S n I b = some J ∧
        InlTab T J
  | 0, b, _, _, I, m, _, h => by
    rw [inlinedM] at h
    cases h
  | n + 1, b, hn, hb, I, m, hI, h => by
    have hm : T.inl b = some m := hT _ b m hn h
    rw [inlinedM] at h
    obtain ⟨nm, hc, hw⟩ := Option.bind_eq_some_iff.mp h
    cases hg : Treap.get I b with
    | some v =>
      have e : v = m := by
        have h2 := hI b v hg
        rw [hm] at h2
        cases h2
        rfl
      subst e
      have hh : Treap.has I b = true := by
        unfold Treap.has
        rw [hg]
        rfl
      refine ⟨I, ?_, ?_, hI⟩
      · simp only [inlinedN, inlinedStep, setInl_inl, hg]
      · rw [inlEnterO, if_pos hh]
    | none =>
      have hh : ¬ Treap.has I b = true := by
        unfold Treap.has
        rw [hg]
        exact Bool.false_ne_true
      obtain ⟨J, w, f, iJ⟩ := inlWalkN_spec (T := T) (S := S) (K := K) (code := code) hhot hcalls c hsc
        (fun x hx I' m' hI' h' =>
          inlinedN_spec hcode hhot hcalls c hcl hsc n0 hT n x (Nat.le_of_succ_le hn) hx I' m' hI' h')
        nm m I (hcl b nm hb hc) hI hw
      refine ⟨Treap.put J b m, ?_, ?_, ?_⟩
      · simp only [inlinedN, inlinedStep, setInl_inl, hg, hcode, hc, Option.bind_some, w, Option.map_some,
          setInl_setInl]
      · rw [inlEnterO, if_neg hh, hc]
        show ((inlKids T S nm).foldlM (inlEnterO T S n) I).map (fun a => inlPut T a b) = some (Treap.put J b m)
        rw [f]
        show some (inlPut T J b) = some (Treap.put J b m)
        unfold inlPut
        rw [hm]
      · intro x v hx
        rw [Treap.get_put] at hx
        by_cases e : x = b
        · rw [if_pos e] at hx
          cases hx
          rw [e]
          exact hm
        · rw [if_neg e] at hx
          exact iJ x v hx

end Spec

/-! ## At the state -/

/-- The table that reads `inl.cache` first has every entry of that `inl.cache`. -/
theorem inlTab_tabX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit))
    (scc : M Bell Unit) (inl : M Bell Nomm) : InlTab (tabX fS L j sccs scc inl) inl := by
  intro x m h
  show (Treap.get inl x).or ((tabX0 fS L j sccs scc).inl x) = some m
  rw [h]
  rfl

/-- **`+inlined` at the state** (the table `tabX` of the state, under `InlInv`): at a bell `b` with the table's
nomm `m`, the Nock's function returns `m` and the cache with `inl` what `inlEnterO` leaves, at the depth "number
of bells of the code table" + 1.  `I` is the `inl.cache` the arm is entered with (the one of the state the table
was read off, or a later one of the run: `InlTab` is kept). -/
theorem inlinedX_spec {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX fS L sccs scc))
    (K : Bell → Prop) (hcl : ∀ b m, K b → realOf L.code b = some m → ∀ x, x ∈ infoB m → K x)
    (c : PokeM.Cache M TM (CRX M))
    (hsc : ∀ x, K x → ∃ s, Treap.get c.sccs x = some s ∧ (ordX fS L j sccs scc x).1 = tapKeys s)
    {b : Bell} {m : Nomm} (hb : K b) (hm : (tabX fS L j sccs scc inl).inl b = some m)
    (I : M Bell Nomm) (hI : InlTab (tabX fS L j sccs scc inl) I) :
    ∃ J, inlinedX L ((Treap.tap L.code).length + 1) b (setInl c I) = some (m, setInl c J) ∧
      inlEnterO (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) I b = some J ∧
      InlTab (tabX fS L j sccs scc inl) J := by
  rw [tabX_eq hi hT] at hI hm ⊢
  have hT' : ∀ k x m, k ≤ (Treap.tap L.code).length + 1 →
      inlinedM (tabX0 fS L j sccs scc) (ordX fS L j sccs scc) k x = some m →
      (tabX0 fS L j sccs scc).inl x = some m := by
    intro k x m hk h
    have h0 : inlinedM (tab0X L j) (ordX fS L j sccs scc) k x = some m := by
      rw [← inlinedM_withInl (tab0X L j) (ordX fS L j sccs scc) (fun _ => (Treap.tap L.code).length) k x]
      exact h
    have h2 := inlinedM_mono (tab0X L j) (ordX fS L j sccs scc) k ((Treap.tap L.code).length + 1 - k) x m h0
    have e : k + ((Treap.tap L.code).length + 1 - k) = (Treap.tap L.code).length + 1 := by omega
    rw [e] at h2
    exact h2
  have hm' : inlinedM (tabX0 fS L j sccs scc) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) b =
      some m := by
    show inlinedM (withInl (tab0X L j) (ordX fS L j sccs scc) (fun _ => (Treap.tap L.code).length))
      (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) b = some m
    rw [inlinedM_withInl]
    exact hm
  exact inlinedN_spec (T := tabX0 fS L j sccs scc) (S := ordX fS L j sccs scc) (K := K)
    (code := realOf L.code) (hot := fun _ => false)
    (calls := fun b => ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD [])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c hcl hsc _ hT' _ b (Nat.le_refl _) hb I m hI hm'

/-- **`InlTab` is kept by what `+inlined` writes**: a map that is the start map with the table's nomm at some
bells. -/
theorem InlTab.char {T : Drv.Tab} {I J : M Bell Nomm} {P : Bell → Prop} (hI : InlTab T I)
    (h : InlChar T I J P) : InlTab T J := by
  intro x m hx
  by_cases hp : P x
  · rw [(h x).1 hp] at hx
    exact hx
  · rw [(h x).2 hp] at hx
    exact hI x m hx

/-- **`InlTab` rides beside `StepQ`**: a step of the compile on demand keeps it. -/
theorem StepQ.inlTab {T : Drv.Tab} {S : Bell → List Bell × List Bell} {N : Nat}
    {c c' : PokeM.Cache M TM (CRX M)} (h : StepQ T S N c c') (hI : InlTab T c.rest.inl) :
    InlTab T c'.rest.inl := by
  obtain ⟨-, bs, -, f⟩ := h
  exact InlTab.char hI (inlRoots_char N bs _ _ f)

/-- **`+inlined` within the compile of one root** (the hypotheses of `closingX_drv`): at a bell `b` that the root
`func` reaches by calls, with the table's nomm `m`, on a cache whose `sccs` is the one the root's `+scc-of` left.
The class of every bell the walk reaches is a hit of `sccs.cache` and is the class the driver's table reads
(`sccsHitX`, from `SccsOK` and the root's key); the bells reached are closed under the direct callees of the code
(`CallsCover`). -/
theorem inlinedX_closing {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) (hkey : Treap.get sccs func = some scc) (c : PokeM.Cache M TM (CRX M))
    (hc : c.sccs = sccs) {b : Bell} {m : Nomm} (hb : CReach L.code func b)
    (hm : (tabX sccFuelX L j sccs scc inl).inl b = some m) (I : M Bell Nomm)
    (hI : InlTab (tabX sccFuelX L j sccs scc inl) I) :
    ∃ J, inlinedX L ((Treap.tap L.code).length + 1) b (setInl c I) = some (m, setInl c J) ∧
      inlEnterO (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1) I b =
        some J ∧
      InlTab (tabX sccFuelX L j sccs scc inl) J := by
  subst hc
  exact inlinedX_spec hinl (sccX_sccT sccFuelX_ok hS hin hscc) (CReach L.code func)
    (fun b m hb hbm x hx => CReach.trans hb (CReach.one (calls_of_callB hcov hbm (infoB_sub_callB m x hx))))
    c (fun x hx => by
      obtain ⟨sc, h1, h2, -⟩ := sccsHitX (j := j) hS hscc hkey hx
      exact ⟨sc, h1, h2⟩) hb hm I hI

/-- **The binder `J` of `BodyLink` at the instance**: every entry of `inl.cache` of a cache of the Nock's side
is the table's nomm of its bell.  At the root `inlTab_tabX` pays it; inside a class `InlI.inlTab` (`MemRun.lean`)
carries it from the entry cache. -/
def InlJ (T : Drv.Tab) (sccs0 : FinMap Bell (FinMap Bell Unit)) (c : KX sccs0) : Prop := InlTab T c.1.rest.inl

end Formalization.Link

#print axioms Formalization.Link.inlinedN_link
#print axioms Formalization.Link.StepQ.inlTab
#print axioms Formalization.Link.inlinedX_closing
#print axioms Formalization.Link.inlWalkN_spec
#print axioms Formalization.Link.inlinedN_spec
#print axioms Formalization.Link.inlinedX_spec
