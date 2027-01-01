import proofs.Link.Support.MoldsGen
import proofs.Link.Support.StdLib
import proofs.Link.Molds.Bell
import proofs.Link.Library.LookSet
import proofs.Link.Library.ModelFacts
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.SccLoopSoftTry

/-!
# The molds of the soft calls: `soft-part`, `soft-call`, the state with its two tables, `(map @uvre @)`

    +$  soft-part  [o=@uwoo at=@ pre=@]
    +$  soft-call  [kin=?(%call %tail %mean) b=bell rin=(unit ring) ned=need sur=need-ordered plain head last
                    pros=(list @uvre) ret=rets out
                    aux=$@(~ [epil=@uwoo body=*]) key=(unit *) req=(list [src=@uvre ned=need at=@ pre=@])]

The state `gen` of the door is `genNoun g fr` with the frame `fr = [cache soft sofp sofs mine]`
(`proofs/Link/Support/MoldsGen.lean`).  The arms that write `soft.gen` or `sofp.gen` have their models on `GenSf`
(`CMS`): `genSfNoun s cache sofs` is the state with the two tables of the model at their places in the frame, the
cache and `sofs` any nouns.  The noun `sofs` of these statements is the END of the frame, the pair `[sofs mine]`
of the Hoon: an arm that reads `mine.gen` is stated at `C sofs mine.toNoun` (`softFrame_mine`).

The model keeps the map of `+soft-axes` as an association list whose first match is the last `+put:by`: `alMap` is
the map those puts make, `get_alMap` its reads.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The map type of the compiler model at the pill's `+mug`. -/
abbrev TMk (ν : Type) : Type := Compiler.TreapMap Hoon.mugF ν

def softPartNoun (p : SoftPart) : Noun := C (A p.o) (C (A p.node) (A p.pre))
theorem softPartNoun_mk (o n p : Nat) : softPartNoun ⟨o, n, p⟩ = C (A o) (C (A n) (A p)) := rfl

/-- `?(%call %tail %mean)`, the model's 0, 1, 2. -/
def kinNoun : Nat → Noun
  | 0 => A 0x6c6c6163
  | 1 => A 0x6c696174
  | _ => A Tag.mean

/-- `aux=(unit *)`: the hinted formula of a `%mean`. -/
def auxNoun : Option Noun → Noun
  | none => A 0
  | some b => C (A 0) b

/-- `[src=@uvre ned=need at=@ pre=@]`. -/
def reqNoun (q : Nat × Need × Nat × Nat) : Noun := C (A q.1) (C (needNoun q.2.1) (C (A q.2.2.1) (A q.2.2.2)))

def softCallNoun (c : SoftCall) : Noun :=
  C (kinNoun c.kin) (C c.b.toNoun (C (unitNoun Ring.toNoun c.rin) (C (needNoun c.ned) (C c.sur.toNoun
    (C (A c.plain) (C (A c.head) (C (A c.last) (C (listNoun A c.pros) (C c.ret.toNoun (C (A c.out)
      (C (unitNoun id c.aux) (C (unitNoun id c.key) (listNoun reqNoun c.req)))))))))))))

/-- The entry that `+soft-new` writes, read as the encoder's (its `req` is `~`). -/
theorem softCall_fold (k : Nat) (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd)
    (p h l : Nat) (pros : List Nat) (ret : Rets) (out : Nat) (aux : Option Noun) (key : Option Noun) :
    C (kinNoun k) (C b.toNoun (C (unitNoun Ring.toNoun rin) (C (needNoun ned) (C sur.toNoun
      (C (A p) (C (A h) (C (A l) (C (listNoun A pros) (C ret.toNoun (C (A out)
        (C (unitNoun id aux) (C (unitNoun id key) (A 0)))))))))))))
      = softCallNoun ⟨k, b, rin, ned, sur, p, h, l, pros, ret, out, aux, key, []⟩ := rfl

/-- The frame `[cache soft sofp sofs mine]` with the two soft tables of the model; `sofs` is the end of the frame,
the Hoon's `[sofs mine]`. -/
def softFrame (soft : TMk SoftCall) (sofp : TMk SoftPart) (cache sofs : Noun) : Noun :=
  C cache (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs))

/-- The frame of a function that returns its product in the shape `mine`. -/
theorem softFrame_mine (soft : TMk SoftCall) (sofp : TMk SoftPart) (cache sofs : Noun) (mine : Rets) :
    softFrame soft sofp cache (C sofs mine.toNoun)
      = C cache (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C sofs mine.toNoun))) :=
  rfl

/-- **`gen` of an arm that reads or writes the soft tables.** -/
def genSfNoun (s : GenSf (Compiler.TreapMap Hoon.mugF)) (cache sofs : Noun) : Noun :=
  genNoun s.g (softFrame s.soft s.sofp cache sofs)

theorem genSfNoun_mk (g : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart)
    (cache sofs : Noun) : genSfNoun ⟨g, soft, sofp⟩ cache sofs = genNoun g (softFrame soft sofp cache sofs) := rfl

/-! ## `(map @uvre @)` of `+soft-axes`, `+soft-fits` -/

/-- `(map @ @uvre)` and `(map @uvre @)` as an association list (a name without parentheses, for the binders of
the scripts). -/
abbrev AxMap : Type := List (Nat × Nat)

/-- The map that the puts of an association list make, the head put last. -/
def alMap : List (Nat × Nat) → TMk Nat
  | [] => HoonMap.empty
  | p :: m => HoonMap.put (alMap m) p.1 p.2

theorem alMap_cons (r a : Nat) (m : List (Nat × Nat)) : HoonMap.put (alMap m) r a = alMap ((r, a) :: m) := rfl

theorem alMap_nil : HoonMap.toNoun A (alMap []) = A 0 := HoonMap.toNoun_empty _

theorem get_alMap (m : List (Nat × Nat)) (k : Nat) : HoonMap.get (alMap m) k = m.lookup k := by
  induction m with
  | nil => exact HoonMap.get_empty k
  | cons p m ih =>
    obtain ⟨r, a⟩ := p
    rw [alMap, HoonMap.get_put, List.lookup_cons, ih]
    by_cases h : k = r
    · subst h; simp
    · have h' : (k == r) = false := by simpa using h
      simp [h, h']

/-! ## `+soft-make` by its cases -/

/-- The prefix that `+soft-rel` returns is an axis. -/
theorem softRel_pre {node pre x n p : Nat} (h : softRel node pre x = some (n, p)) : 1 ≤ p := by
  unfold softRel at h
  by_cases h0 : node = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; omega
  · simp only [h0, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    cases d with
    | some d => simp only [Option.some.injEq, Prod.mk.injEq] at h; have := gep_pos hd; omega
    | none =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, _, h⟩ := h
      cases y <;> simp only [Prod.mk.injEq] at h <;> omega

/-- `+soft-make` where it returns: nothing for an empty need, else one entry under a fresh label. -/
theorem softMake_cases {S : Type} [HoonSet S] {p : SoftPart} {x s : Nat} {way : LazyWay} {sur : Sure S}
    {sf : GenSf (Compiler.TreapMap Hoon.mugF)} {r : List (LazyEnt S) × GenSf (Compiler.TreapMap Hoon.mugF)}
    (h : softMake p x s way sur sf = some r) :
    (Lazy.sureEmpty sur = true ∧ r = ([], sf)) ∨
    (Lazy.sureEmpty sur = false ∧ ∃ n q l sf', softRel p.node p.pre x = some (n, q) ∧ 1 ≤ q ∧
      softName ⟨p.o, n, if n = 0 then 1 else Hoon.pegF s q⟩ sf = some (l, sf') ∧ r = ([⟨l, way, sur⟩], sf')) := by
  unfold softMake at h
  cases he : Lazy.sureEmpty sur with
  | true =>
    simp only [he, ↓reduceIte, pure, StateT.pure, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | false =>
    refine Or.inr ⟨rfl, ?_⟩
    simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases hr : softRel p.node p.pre x with
    | none => simp [hr, crashS] at h
    | some nq =>
      obtain ⟨n, q⟩ := nq
      simp only [hr, bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure, Option.some.injEq] at h
      obtain ⟨⟨l, sf'⟩, h1, h2⟩ := h
      exact ⟨n, q, l, sf', rfl, softRel_pre hr, h1, h2.symm⟩

end Link
end Formalization
