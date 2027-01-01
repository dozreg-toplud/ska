import proofs.Total.InstanceTypes
import proofs.Total.TapKeys
import proofs.Model.Ska.Rets

/-!
# `+rets-scc` as the Nock computes it, on the cache of the poke model

The arm `+rets-scc` returns the cache: it enters `+inlined` at every member of the SCC (which writes
`inl.cache`), walks the callees of each member and calls itself at the SCC of a callee that has no entry in
`rets.cache` yet, then runs the fixed point of the forms of the members and writes their shapes into
`rets.cache`.

The model of the arm (`retsScc`, `proofs/Model/Ska/Rets.lean`) is a function of four tables (`inl`, `hot`,
`kids`, `S`) and of `rets.cache` as a list of entries.  It is not the function of the Nock: the Nock reads the
nomm of a member from the cache that `+inlined` has just written, takes the callees from a set (the order of
`rep:in`, each once), and hands the whole cache on.  The functions below follow the Nock, statement for
statement, on the cache of the poke model, as `inlinedN` does for `+inlined` (`InlinedN.lean`).  One function
per bell of the arm, with the variables of the bell's subject for arguments:

* `retsKidN`: the gate of the `rep:in` over the callees of one member;
* `retsMemN`: the gate of the `+roll` over the members (`+inlined`, then the callees);
* `retsStepN`: the gate of the `+roll` of one round of the fixed point, and `retsRoundN`, the round;
* `retsOneN`: the gate of the `+turn` that makes the entries, and `retsEndN`, the cache with them written;
* `retsTrapN`: the trap `|-` with `fuel`, to the cache it returns;
* `retsHotOneN`: the gate of the `+murn`, and `retsLoc0N`, `loc` at the start;
* `retsSccStep`: the body of the gate once, the arm at the SCC of a callee as `rec`;
* `retsSccN`: the arm at most `n` deep through the SCCs of the callees, and `retsSccN_link`, which closes the
  recursion for a statement about the Nock (the script entries with `rec` abstract are its hypothesis).

What the arm takes of `long-ska` and `jets-hot` is a parameter: `inl` (`+inlined` at a bell on a cache: the nomm
and the cache), `code` (`nomm:(~(got by code.long-ska) m)`), `kids` (the set `(~(uni in (nomm-callees n))
(nomm-callees nomm))`), `hot` (the gate `hot`).  `+scc-of` is read at a hit of `sccs.cache` (the stored set,
`sccs.cache` as it was), as in `inlWalkN`: `none` at a miss, where the Hoon runs `+tarjan`; in the compile on
demand every bell reached has its class since the `+scc-of` of the root.  `none` is also a crash of the Nock, or
the depth `n`.

The file imports the types and the model of the forms only, so that the second facts of the bells do not wait
for the files under `proofs/Sound`.
-/

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.PokeM
open Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total

variable {M : Type → Type → Type} [Treap M]

/-! ## The pieces -/

/-- The cache with another `rets.cache`. -/
def setRets (c : PokeM.Cache M TM (CRX M)) (J : M Bell Rets) : PokeM.Cache M TM (CRX M) :=
  { c with rest := { c.rest with rets := J } }

/-- **The gate of the `rep:in` over the callees of a member**:
`|=  [c=bell cache=_cache]  ?:  |((~(has in scc) c) (~(has by rets.cache) c))  cache`, else `+scc-of` at `c` (a
hit: the stored set) and the arm at that set. -/
def retsKidN (rec : M Bell Unit → PokeM.Cache M TM (CRX M) → Option (PokeM.Cache M TM (CRX M)))
    (scc : M Bell Unit) (c : Bell) (cache : PokeM.Cache M TM (CRX M)) : Option (PokeM.Cache M TM (CRX M)) :=
  if (Treap.has scc c || Treap.has cache.rest.rets c) = true then some cache else
  (Treap.get cache.sccs c).bind fun s => rec s cache

/-- **The gate of the `+roll` over the members**: `+inlined` at the member (its cache is the new cache), then
the `rep:in` over the union of the callees of the inlined nomm and of the nomm of the code table. -/
def retsMemN (inl : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M)))
    (code : Bell → Option Nomm) (kids : Nomm → Nomm → M Bell Unit)
    (rec : M Bell Unit → PokeM.Cache M TM (CRX M) → Option (PokeM.Cache M TM (CRX M)))
    (scc : M Bell Unit) (m : Bell) (cache : PokeM.Cache M TM (CRX M)) : Option (PokeM.Cache M TM (CRX M)) :=
  (inl m cache).bind fun r =>
  (code m).bind fun nomm =>
    (Treap.rap (kids r.1 nomm)).foldlM (fun s p => retsKidN rec scc p.1 s) r.2

/-- **The gate of the `+roll` of one round of the fixed point**: `|=  [m=bell any=_`?`| loc=_loc]`.  A hot
member stays; else the form of the member's inlined nomm (`(~(got by inl.cache) m)`), cut at `form-depth`,
replaces the entry of `loc` when it differs from it (`%top` with no entry). -/
def retsStepN (hot : Bell → Bool) (scc : M Bell Unit) (inlc : M Bell Nomm) (ext : M Bell Rets)
    (m : Bell) (any : Bool) (loc : M Bell ProdForm) : Option (Bool × M Bell ProdForm) :=
  if hot m = true then some (any, loc) else
  (Treap.get inlc m).bind fun nm =>
  (formOf nm ProdForm.one (tapKeys scc) (Treap.get loc) (Treap.get ext)).map fun f0 =>
    if formCap f0 formDepth = (Treap.get loc m).getD ProdForm.top then (any, loc)
    else (true, Treap.put loc m (formCap f0 formDepth))

/-- One round: `(roll mem ..)` from `[| loc]`. -/
def retsRoundN (hot : Bell → Bool) (scc : M Bell Unit) (inlc : M Bell Nomm) (ext : M Bell Rets)
    (mem : List Bell) (loc : M Bell ProdForm) : Option (Bool × M Bell ProdForm) :=
  mem.foldlM (fun s p => retsStepN hot scc inlc ext p s.1 s.2) (false, loc)

/-- **The gate of the `+turn` at the end**: `|=(b=bell [b (rets-trim (form-rets (~(gut by loc.res) b %top))
rets-max)])`, the entry of one member. -/
def retsOneN (loc : M Bell ProdForm) (b : Bell) : Bell × Rets :=
  (b, retsTrim (formRets ((Treap.get loc b).getD ProdForm.top)) retsMax)

/-- The cache at the end: the entries of the members put into `rets.cache` (`gas:by` of the `+turn`). -/
def retsEndN (mem : List Bell) (c : PokeM.Cache M TM (CRX M)) (loc : M Bell ProdForm) : PokeM.Cache M TM (CRX M) :=
  setRets c ((mem.map (retsOneN loc)).foldl (fun m p => Treap.put m p.1 p.2) c.rest.rets)

/-- **The trap** (`|-` with `fuel`): rounds while one changes an entry and the fuel lasts; a round that changed
an entry with no fuel left empties `loc` (`=?  loc.res  any.res  ~`); then the entries are written. -/
def retsTrapN (hot : Bell → Bool) (scc : M Bell Unit) (mem : List Bell) (c : PokeM.Cache M TM (CRX M)) :
    Nat → M Bell ProdForm → Option (PokeM.Cache M TM (CRX M))
  | 0, loc =>
    (retsRoundN hot scc c.rest.inl c.rest.rets mem loc).map fun res =>
      retsEndN mem c (if res.1 = true then Treap.empty else res.2)
  | fuel + 1, loc =>
    (retsRoundN hot scc c.rest.inl c.rest.rets mem loc).bind fun res =>
      if res.1 = true then retsTrapN hot scc mem c fuel res.2 else some (retsEndN mem c res.2)

/-- **The gate of the `+murn`**: `|=(b=bell ?:((hot b) `[b %one] ~))`. -/
def retsHotOneN (hot : Bell → Bool) (b : Bell) : Option (Bell × ProdForm) :=
  if hot b = true then some (b, ProdForm.one) else Option.none

/-- `loc` at the start: `[b %one]` for the hot members (`(murn mem ..)`, `gas:by` into the empty map). -/
def retsLoc0N (hot : Bell → Bool) (mem : List Bell) : M Bell ProdForm :=
  (mem.filterMap (retsHotOneN hot)).foldl (fun m p => Treap.put m p.1 p.2) Treap.empty

/-! ## The arm -/

/-- **The body of the gate of `+rets-scc`, once**: the hit (every member has an entry of `rets.cache`), else the
`+roll` over the members and the trap on the cache it leaves.  `rec` is the arm at the SCC of a callee. -/
def retsSccStep (inl : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M)))
    (code : Bell → Option Nomm) (kids : Nomm → Nomm → M Bell Unit) (hot : Bell → Bool)
    (rec : M Bell Unit → PokeM.Cache M TM (CRX M) → Option (PokeM.Cache M TM (CRX M)))
    (scc : M Bell Unit) (cache : PokeM.Cache M TM (CRX M)) : Option (PokeM.Cache M TM (CRX M)) :=
  if (tapKeys scc).all (fun b => Treap.has cache.rest.rets b) = true then some cache else
  ((tapKeys scc).foldlM (fun s p => retsMemN inl code kids rec scc p s) cache).bind fun c1 =>
    retsTrapN hot scc (tapKeys scc) c1 retsFuel (retsLoc0N hot (tapKeys scc))

/-- **`+rets-scc` as the Nock computes it**, at most `n` deep through the SCCs of the callees. -/
def retsSccN (inl : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M)))
    (code : Bell → Option Nomm) (kids : Nomm → Nomm → M Bell Unit) (hot : Bell → Bool) :
    Nat → M Bell Unit → PokeM.Cache M TM (CRX M) → Option (PokeM.Cache M TM (CRX M))
  | 0, _, _ => Option.none
  | n + 1, scc, c => retsSccStep inl code kids hot (retsSccN inl code kids hot n) scc c

/-- **The recursion of the arm through the SCCs of the callees, closed**: a statement `N` about the arm that
holds of one body (`retsSccStep`) whenever it holds of the recursion handed to it holds of `retsSccN` at every
depth.  (`N scc c c1`: "the Nock of the gate on `scc` and the cache `c` returns the noun of `c1`"; the hypothesis
is the script entries of the gate and of its inner bells, with `rec` abstract.) -/
theorem retsSccN_link {inl : Bell → PokeM.Cache M TM (CRX M) → Option (Nomm × PokeM.Cache M TM (CRX M))}
    {code : Bell → Option Nomm} {kids : Nomm → Nomm → M Bell Unit} {hot : Bell → Bool}
    (N : M Bell Unit → PokeM.Cache M TM (CRX M) → PokeM.Cache M TM (CRX M) → Prop)
    (hstep : ∀ rec : M Bell Unit → PokeM.Cache M TM (CRX M) → Option (PokeM.Cache M TM (CRX M)),
      (∀ s c1 r1, rec s c1 = some r1 → N s c1 r1) →
      ∀ scc c r, retsSccStep inl code kids hot rec scc c = some r → N scc c r) :
    ∀ (n : Nat) (scc : M Bell Unit) (c r : PokeM.Cache M TM (CRX M)),
      retsSccN inl code kids hot n scc c = some r → N scc c r
  | 0, scc, c, r, h => by
    rw [retsSccN] at h
    cases h
  | n + 1, scc, c, r, h =>
    hstep (retsSccN inl code kids hot n) (fun s c1 r1 h1 => retsSccN_link N hstep n s c1 r1 h1) scc c r h

end Formalization.Link
