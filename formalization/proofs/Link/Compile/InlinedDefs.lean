import proofs.Sound.Analysis.PokeBake
import proofs.Total.TapKeys
import proofs.Total.InstanceTypes
import proofs.Total.Inlined

/-!
# `+inlined` as the Nock computes it: the functions

`inlWalkN`, `inlinedStep`, `inlinedN` (with `inlinedN_link`, which closes the recursion) and `inlinedX`: the arm on
the cache of the poke model, statement for statement.  What they are and why they are not the older models is said in
`InlinedN.lean`, which proves the equation with those.  The functions stand in a file of their own, on the types only,
so that the generated links of `+inlined` do not wait for the files that equation needs.
-/

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## The function -/

/-- `?=([* ~ ~] s)` (Hoon 3668) on the list of the members: one member. -/
def oneL : List Bell → Bool
  | [_] => true
  | _ => false

/-- `?=([* ~ ~] s)` (Hoon 3668) on a set of bells. -/
def oneB (s : M Bell Unit) : Bool := oneL (tapKeys s)

/-- The cache with another `inl.cache`. -/
def setInl (c : PokeM.Cache M TM (CRX M)) (J : M Bell Nomm) : PokeM.Cache M TM (CRX M) :=
  { c with rest := { c.rest with inl := J } }

theorem setInl_sccs (c : PokeM.Cache M TM (CRX M)) (J : M Bell Nomm) : (setInl c J).sccs = c.sccs := rfl

theorem setInl_inl (c : PokeM.Cache M TM (CRX M)) (J : M Bell Nomm) : (setInl c J).rest.inl = J := rfl

theorem setInl_setInl (c : PokeM.Cache M TM (CRX M)) (J J' : M Bell Nomm) :
    setInl (setInl c J) J' = setInl c J' := rfl

/-- **The walk of `+inlined` with the cache** (Hoon 3650 to 3720), the cache threaded in the Hoon's order;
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
      | some (cb, k, ka) =>
        if (k.isNone && safeFolFol q && !hot cb) = true then
          (Treap.get d.2.sccs cb).bind fun s =>
            if (oneB s && !((calls cb).contains cb)) = true then
              (rec cb d.2).map fun m =>
                (if inlineMax < nommSize m.1 then Nomm.n2 a.1 d.1 (some (cb, k, ka)) else Nomm.n7 a.1 m.1, m.2)
            else some (Nomm.n2 a.1 d.1 (some (cb, k, ka)), d.2)
        else some (Nomm.n2 a.1 d.1 (some (cb, k, ka)), d.2)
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

/-- **The body of the gate of `+inlined`, once** (Hoon 3639 to 3649): the hit of `inl.cache`, else the walk over
the nomm of `b` and the write of its nomm at `b`; `rec` is the arm at a callee. -/
def inlinedStep (code : Bell → Option Nomm) (hot : Bell → Bool) (calls : Bell → List Bell)
    (rec : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))) (b : Bell)
    (c : PokeM.Cache M TM (CRX M)) : Option (Nomm × PokeM.Cache M TM (CRX M)) :=
  match Treap.get c.rest.inl b with
  | some nm => some (nm, c)
  | Option.none =>
    (code b).bind fun nm => (inlWalkN hot calls rec nm c).map fun r =>
      (r.1, setInl r.2 (Treap.put r.2.rest.inl b r.1))

/-- **`+inlined` as the Nock computes it** (Hoon 3630 to 3720), at most `n` deep through the callees: the nomm
and the cache.  `code b` is `nomm:(~(got by code.long-ska) b)`, `hot` the gate of 3421, `calls c` the members of
`(~(gut by calls.long-ska) c ~)`. -/
def inlinedN (code : Bell → Option Nomm) (hot : Bell → Bool) (calls : Bell → List Bell) :
    Nat → Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))
  | 0, _, _ => Option.none
  | n + 1, b, c => inlinedStep code hot calls (inlinedN code hot calls n) b c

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

end Formalization.Link
