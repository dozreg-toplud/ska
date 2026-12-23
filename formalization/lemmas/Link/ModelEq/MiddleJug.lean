import lemmas.Link.ModelEq.TopoSet
import lemmas.Link.State.JugLaws
import lemmas.Ska.OptMiddle

/-!
# `+remove-empty-middle` with `readers` as a jug and `sub` as a map (track L2M, run two)

```hoon
++  remove-empty-middle
  |=  blocks=(map @uwoo blob)
  =/  readers=(jug @uvre @uwoo)
    ?.  %-  ~(any by blocks)
        |=(b=blob &(?=(^ par.b) ?=(~ body.b) ?=(%hop -.fin.b)))
      ~
    %-  ~(rep by blocks)
    |=  [[o=@uwoo b=blob] acc=(jug @uvre @uwoo)]
    =/  put  |=([r=@uvre acc=(jug @uvre @uwoo)] (~(put ju acc) r o))
    =.  acc  (roll (get-regs fin.b) put(acc acc))
    %+  roll  body.b
    |=  [op=pole acc=_acc]
    (roll (get-regs op) put(acc acc))
  ..
  ++  rewrite-hop
    ..
    ?.  %+  levy  par.nex
        |=(p=@uvre =(~ (~(del in (~(get ju readers) p)) there.j)))
      j
    =/  sub=(map @uvre (unit @uvre))  ..  (~(put by sub) i.par i.args)
    =/  pass  |=(a=(unit @uvre) ?~(a ~ (~(gut by sub) u.a a)))
```

The model (`lemmas/Ska/OptMiddle.lean`) has `readers` as a FUNCTION `readersOf bl : Nat → List Nat` (a filter over
the keys), `sub` as a function `Nat → Option (Option Nat)`, and does not have the test `~(any by blocks)`: it
reads `readersOf bl` always.  The Nock run holds a jug (a treap of treaps) and a map.  The twins are in the shape
the Nock computes:

* `mkSubT`, `passArgT`: `sub` on the tree's map of atom keys (`HoonMap`), `pass` by `+gut:by`.
* `rewriteHopT bl rd`: `readers` a jug `rd : M Nat (M Nat Unit)` on any treap (`[Treap M]`, `Jug.getJu` of
  `lemmas/Link/State/Jug.lean`), the test `(Treap.tap (Treap.del (getJu rd p) there.j)).isEmpty`.
* `readersT bl`: the jug as the Hoon builds it: `~` unless some block passes `emptyHop`, else the fold over the
  keys (`+rep:by`) of `rdBlock` (the `+roll`s of `+put:ju`).
* `middleFinT`, `removeEmptyMiddleT`.

ONE refinement theorem, NO side condition:

* **`removeEmptyMiddleT_eq`**: `removeEmptyMiddleT M fuel bl = removeEmptyMiddle fuel bl`.

Inside it, for the links of the inner arms:

* `rewriteHopT_eq`: under `RdAgree bl rd rd'` (the jug and the function answer the test alike at every parameter
  of an empty block that ends in a `%hop`: the only places where `+rewrite-hop` reads `readers`), `rewriteHopT bl
  rd n j = rewriteHop bl rd' n j`.
* `readersT_agree`: `RdAgree bl (readersT bl) (readersOf bl)`.  Where some block passes `emptyHop` the jug has
  the members of `readersOf` (`readersT_of`, from track ST's `memJu_gasJu`); where none does the jug is `~` and
  every block that `+rewrite-hop` reads it for has no parameter.  THE TEST THAT THE MODEL DROPS IS NOT A
  DIFFERENCE OF THE TWO: it is this second case.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

variable {Map : Type → Type} [HoonMap Map] {M : Type → Type → Type} [Treap M] [TKey Nat]

/-! ## `sub` -/

/-- The map `sub` of `rewrite-hop`, on a map. -/
def mkSubT : List Nat → List (Option Nat) → Map (Option Nat) → Option (Map (Option Nat))
  | [], [], s => some s
  | [], _ :: _, _ => none
  | _ :: _, [], _ => none
  | p :: ps, a :: as, s => mkSubT ps as (HoonMap.put s p a)

/-- `pass` of `rewrite-hop` on the map: `?~(a ~ (~(gut by sub) u.a a))`. -/
def passArgT (s : Map (Option Nat)) : Option Nat → Option Nat
  | none => none
  | some a => (HoonMap.get s a).getD (some a)

/-- The map answers every register as the model's function. -/
def SubOf (m : Map (Option Nat)) (s : Nat → Option (Option Nat)) : Prop := ∀ q, HoonMap.get m q = s q

theorem SubOf.empty : SubOf (HoonMap.empty : Map (Option Nat)) (fun _ => none) := fun q => HoonMap.get_empty q

theorem mkSubT_rel : ∀ (ps : List Nat) (as : List (Option Nat)) (m : Map (Option Nat))
    (s : Nat → Option (Option Nat)), SubOf m s → OptRel SubOf (mkSubT ps as m) (mkSub ps as s)
  | [], [], m, s, h => by simpa [mkSubT, mkSub, OptRel] using h
  | [], _ :: _, m, s, h => by simp [mkSubT, mkSub, OptRel]
  | _ :: _, [], m, s, h => by simp [mkSubT, mkSub, OptRel]
  | p :: ps, a :: as, m, s, h => by
      rw [mkSubT, mkSub]
      exact mkSubT_rel ps as _ _ (fun q => by rw [HoonMap.get_put, h q])

theorem passArgT_eq {m : Map (Option Nat)} {s : Nat → Option (Option Nat)} (h : SubOf m s) (a : Option Nat) :
    passArgT m a = passArg s a := by
  cases a with
  | none => rfl
  | some a => simp [passArgT, passArg, h a]

/-! ## `+rewrite-hop` -/

/-- **`rewrite-hop`** with the readers as a jug. -/
def rewriteHopT (bl : Map Blob) (rd : M Nat (M Nat Unit)) : Nat → Jmp → Option Jmp
  | 0, _ => none
  | n + 1, j =>
    (HoonMap.get bl j.there).bind fun nex =>
      if nex.body ≠ [] then some j else
      match nex.fin with
      | Termin.hop t =>
        if !(nex.par.all fun p => (Treap.tap (Treap.del (getJu rd p) j.there)).isEmpty) then some j else
        (mkSubT nex.par j.args (HoonMap.empty : Map (Option Nat))).bind fun s =>
          rewriteHopT bl rd n ⟨t.args.map (passArgT s), t.there⟩
      | _ => some j

/-- The jug has the members of the model's function. -/
def RdOf (rd : M Nat (M Nat Unit)) (rd' : Nat → List Nat) : Prop := ∀ p o, memJu rd p o ↔ o ∈ rd' p

/-- The test of `+rewrite-hop` on the jug is the model's test on the function. -/
theorem rdTest_eq {rd : M Nat (M Nat Unit)} {rd' : Nat → List Nat} (h : RdOf rd rd') (p t : Nat) :
    (Treap.tap (Treap.del (getJu rd p) t)).isEmpty = (rd' p).all (· = t) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.all_eq_true]
  constructor
  · intro he o ho
    by_cases hne : o = t
    · simpa using hne
    · have hm : memJu rd p o := (h p o).2 ho
      have hin : (o, ()) ∈ Treap.tap (Treap.del (getJu rd p) t) := by
        rw [Treap.mem_tap, Treap.get_del, if_neg hne]
        exact hm
      rw [he] at hin
      cases hin
  · intro ha
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    rintro ⟨o, u⟩ ho
    rw [Treap.mem_tap, Treap.get_del] at ho
    by_cases e : o = t
    · rw [if_pos e] at ho
      cases ho
    · rw [if_neg e] at ho
      have := ha o ((h p o).1 ho)
      exact e (by simpa using this)

/-- The jug and the function answer the test of `+rewrite-hop` alike wherever the arm reads `readers`: at a
parameter of an empty block that ends in a `%hop`. -/
def RdAgree (bl : Map Blob) (rd : M Nat (M Nat Unit)) (rd' : Nat → List Nat) : Prop :=
  ∀ o nex t', HoonMap.get bl o = some nex → nex.body = [] → nex.fin = Termin.hop t' → ∀ p ∈ nex.par, ∀ t,
    (Treap.tap (Treap.del (getJu rd p) t)).isEmpty = (rd' p).all (· = t)

theorem RdOf.agree {rd : M Nat (M Nat Unit)} {rd' : Nat → List Nat} (h : RdOf rd rd') (bl : Map Blob) :
    RdAgree bl rd rd' := fun _ _ _ _ _ _ p _ t => rdTest_eq h p t

/-- **`rewrite-hop` on the jug IS the model's on the function.** -/
theorem rewriteHopT_eq (bl : Map Blob) {rd : M Nat (M Nat Unit)} {rd' : Nat → List Nat}
    (h : RdAgree bl rd rd') : ∀ (n : Nat) (j : Jmp), rewriteHopT bl rd n j = rewriteHop bl rd' n j
  | 0, _ => rfl
  | n + 1, j => by
    rw [rewriteHopT, rewriteHop]
    cases hg : HoonMap.get bl j.there with
    | none => rfl
    | some nex =>
      simp only [Option.bind_some]
      by_cases hb : nex.body ≠ []
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
        have hb' : nex.body = [] := by simpa using hb
        cases hf : nex.fin with
        | hop t =>
          simp only
          have ht : (nex.par.all fun p => (Treap.tap (Treap.del (getJu rd p) j.there)).isEmpty)
              = (nex.par.all fun p => (rd' p).all (· = j.there)) := by
            rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            constructor
            · intro H p hp
              rw [← h _ nex t hg hb' hf p hp j.there]
              exact H p hp
            · intro H p hp
              rw [h _ nex t hg hb' hf p hp j.there]
              exact H p hp
          rw [ht]
          split
          · rfl
          · have hs := mkSubT_rel nex.par j.args (HoonMap.empty : Map (Option Nat)) (fun _ => none) SubOf.empty
            revert hs
            cases mkSubT nex.par j.args (HoonMap.empty : Map (Option Nat)) <;>
              cases mkSub nex.par j.args (fun _ => none) <;> simp only [OptRel, Option.bind_some, Option.bind_none]
            · intro _; trivial
            · intro hs; exact hs.elim
            · intro hs; exact hs.elim
            · intro hs
              rename_i s s'
              have e : t.args.map (passArgT s) = t.args.map (passArg s') :=
                List.map_congr_left fun a _ => passArgT_eq hs a
              rw [e]
              exact rewriteHopT_eq bl h n _
        | _ => rfl

/-! ## `readers` -/

/-- One `+roll` of `put`: the label `o` under every register of the list. -/
def rdPuts (o : Nat) (rs : List Nat) (acc : M Nat (M Nat Unit)) : M Nat (M Nat Unit) :=
  rs.foldl (fun a r => putJu a r o) acc

/-- The gate of the `+rep:by` at one block: the registers of the terminator, then of every op. -/
def rdBlock (o : Nat) (b : Blob) (acc : M Nat (M Nat Unit)) : M Nat (M Nat Unit) :=
  b.body.foldl (fun a op => rdPuts o (poleRegs op) a) (rdPuts o (finRegs b.fin) acc)

/-- The test of the `+any:by`: `&(?=(^ par.b) ?=(~ body.b) ?=(%hop -.fin.b))`. -/
def emptyHop (b : Blob) : Bool :=
  !b.par.isEmpty && (b.body.isEmpty && (match b.fin with | Termin.hop _ => true | _ => false))

/-- The `+rep:by` that builds the jug, from any jug. -/
def rdFold (bl : Map Blob) (keys : List Nat) (acc : M Nat (M Nat Unit)) : M Nat (M Nat Unit) :=
  keys.foldl (fun acc o =>
    match HoonMap.get bl o with
    | some b => rdBlock o b acc
    | none => acc) acc

/-- **`readers`** as the Hoon computes it. -/
def readersT [MapKeys Map] (bl : Map Blob) : M Nat (M Nat Unit) :=
  if (MapKeys.keys bl).any (fun o =>
      match HoonMap.get bl o with
      | some b => emptyHop b
      | none => false)
  then rdFold bl (MapKeys.keys bl) Treap.empty
  else Treap.empty

theorem memJu_rdPuts (o : Nat) (rs : List Nat) (acc : M Nat (M Nat Unit)) (p o' : Nat) :
    memJu (rdPuts o rs acc) p o' ↔ memJu acc p o' ∨ (o' = o ∧ p ∈ rs) := by
  have e : rdPuts o rs acc = gasJu acc (rs.map fun r => (r, o)) := by
    unfold rdPuts gasJu
    rw [List.foldl_map]
  rw [e, memJu_gasJu]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨r, hr, e⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at e
      exact Or.inr ⟨e.2.symm, e.1 ▸ hr⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr (List.mem_map.mpr ⟨p, h, rfl⟩)

theorem memJu_rdBody (o : Nat) (p o' : Nat) : ∀ (body : List Pole) (acc : M Nat (M Nat Unit)),
    memJu (body.foldl (fun a op => rdPuts o (poleRegs op) a) acc) p o' ↔
      memJu acc p o' ∨ (o' = o ∧ p ∈ body.flatMap poleRegs)
  | [], acc => by simp
  | op :: body, acc => by
    rw [List.foldl_cons, memJu_rdBody o p o' body, memJu_rdPuts, List.flatMap_cons, List.mem_append]
    constructor
    · rintro ((h | ⟨e, h⟩) | ⟨e, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl h⟩
      · exact Or.inr ⟨e, Or.inr h⟩
    · rintro (h | ⟨e, h | h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨e, h⟩)
      · exact Or.inr ⟨e, h⟩

theorem memJu_rdBlock (o : Nat) (b : Blob) (acc : M Nat (M Nat Unit)) (p o' : Nat) :
    memJu (rdBlock o b acc) p o' ↔ memJu acc p o' ∨ (o' = o ∧ p ∈ blobRegs b) := by
  unfold rdBlock blobRegs
  rw [memJu_rdBody, memJu_rdPuts, List.mem_append]
  constructor
  · rintro ((h | ⟨e, h⟩) | ⟨e, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inl h⟩
    · exact Or.inr ⟨e, Or.inr h⟩
  · rintro (h | ⟨e, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨e, h⟩)
    · exact Or.inr ⟨e, h⟩

theorem memJu_rdFold (bl : Map Blob) (p o' : Nat) : ∀ (keys : List Nat) (acc : M Nat (M Nat Unit)),
    memJu (rdFold bl keys acc) p o' ↔
      memJu acc p o' ∨ (o' ∈ keys ∧ ∃ b, HoonMap.get bl o' = some b ∧ p ∈ blobRegs b)
  | [], acc => by simp [rdFold]
  | o :: keys, acc => by
    have ih := memJu_rdFold bl p o' keys
    unfold rdFold at ih ⊢
    rw [List.foldl_cons, ih, List.mem_cons]
    cases hg : HoonMap.get bl o with
    | none =>
      simp only
      constructor
      · rintro (h | ⟨hk, hb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hk, hb⟩
      · rintro (h | ⟨rfl | hk, b, hb, hp⟩)
        · exact Or.inl h
        · rw [hg] at hb; cases hb
        · exact Or.inr ⟨hk, b, hb, hp⟩
    | some b =>
      simp only
      rw [memJu_rdBlock]
      constructor
      · rintro ((h | ⟨rfl, hp⟩) | ⟨hk, hb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, b, hg, hp⟩
        · exact Or.inr ⟨Or.inr hk, hb⟩
      · rintro (h | ⟨rfl | hk, b', hb, hp⟩)
        · exact Or.inl (Or.inl h)
        · rw [hg] at hb
          cases hb
          exact Or.inl (Or.inr ⟨rfl, hp⟩)
        · exact Or.inr ⟨hk, b', hb, hp⟩

/-- The jug built over all the keys has the members of the model's `readersOf`. -/
theorem readersT_of [MapKeys Map] (bl : Map Blob) :
    RdOf (rdFold bl (MapKeys.keys bl) (Treap.empty : M Nat (M Nat Unit))) (readersOf bl) := by
  intro p o
  rw [memJu_rdFold]
  unfold readersOf
  rw [List.mem_filter]
  constructor
  · rintro (h | ⟨hk, b, hb, hp⟩)
    · exact absurd h (not_memJu_empty _ _)
    · exact ⟨hk, by simp [hb, hp]⟩
  · rintro ⟨hk, h⟩
    cases hb : HoonMap.get bl o with
    | none => simp [hb] at h
    | some b =>
      rw [hb] at h
      exact Or.inr ⟨hk, b, rfl, by simpa using h⟩

/-- **`readers` as the Hoon computes it answers the test as the model's `readersOf`**, wherever
`+rewrite-hop` reads it. -/
theorem readersT_agree [MapKeys Map] (bl : Map Blob) :
    RdAgree bl (readersT bl : M Nat (M Nat Unit)) (readersOf bl) := by
  unfold readersT
  split
  · exact (readersT_of bl).agree bl
  · rename_i hany
    intro o nex t' hg hb hf p hp t
    exfalso
    apply hany
    rw [List.any_eq_true]
    refine ⟨o, (MapKeys.mem_keys bl o).2 (by rw [hg]; rfl), ?_⟩
    rw [hg]
    cases hpar : nex.par with
    | nil => rw [hpar] at hp; cases hp
    | cons x xs => simp [emptyHop, hpar, hb, hf]

/-! ## `+remove-empty-middle` -/

/-- The new terminator of one block, with the readers as a jug. -/
def middleFinT (bl : Map Blob) (rd : M Nat (M Nat Unit)) (fuel : Nat) : Termin → Option Termin
  | Termin.clq s z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.clq s z' o'
  | Termin.eqq l r z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.eqq l r z' o'
  | Termin.brn s z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.brn s z' o'
  | Termin.brz s z o => (rewriteJump bl fuel z).bind fun z' => (rewriteJump bl fuel o).map fun o' => Termin.brz s z' o'
  | Termin.hop t => (rewriteHopT bl rd fuel t).map Termin.hop
  | f => some f

theorem middleFinT_eq (bl : Map Blob) {rd : M Nat (M Nat Unit)} {rd' : Nat → List Nat} (h : RdAgree bl rd rd')
    (fuel : Nat) (f : Termin) : middleFinT bl rd fuel f = middleFin bl rd' fuel f := by
  cases f <;> simp only [middleFinT, middleFin]
  rw [rewriteHopT_eq bl h]

/-- **`+remove-empty-middle`** with `readers` the jug that the Hoon builds. -/
def removeEmptyMiddleT (M : Type → Type → Type) [Treap M] [TKey Nat] [MapKeys Map] (fuel : Nat) (bl : Map Blob) :
    Option (Bool × Map Blob) :=
  (MapKeys.keys bl).foldl (fun acc o =>
    acc.bind fun (ch, nw) => (HoonMap.get bl o).bind fun b =>
      (middleFinT bl (readersT bl : M Nat (M Nat Unit)) fuel b.fin).map fun f' =>
        (ch || decide (f' ≠ b.fin), HoonMap.put nw o { b with fin := f' }))
    (some (false, HoonMap.empty))

/-- **`+remove-empty-middle` on the jug IS the model.** -/
theorem removeEmptyMiddleT_eq [MapKeys Map] (fuel : Nat) (bl : Map Blob) :
    removeEmptyMiddleT M fuel bl = removeEmptyMiddle fuel bl := by
  unfold removeEmptyMiddleT removeEmptyMiddle
  simp only [middleFinT_eq bl (readersT_agree (M := M) bl)]

end Link
end Formalization

#print axioms Formalization.Link.rewriteHopT_eq
#print axioms Formalization.Link.readersT_agree
#print axioms Formalization.Link.removeEmptyMiddleT_eq
