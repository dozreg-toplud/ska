import proofs.Link.Restated.AliasEnds
import proofs.Link.Library.In

/-!
# `+alias`: the restated function equals the model function

**`aliasT_eq`**: for a `join-info` under `JoinLaw`, a `join-imms` under `JoinImmsLaw` and a set whose `tap`
lists no key twice,

    aliasT ji jm nargs bl rev topo = aliasM (pickT M) nargs bl rev topo

with no condition on the input: the three conditions are about the instance (the two joins the Nock computes
and the treap), not about a caller.  The third holds at the treap of the pill link (`finMap_tap_nodup`); the
two joins are not defined here (they are the shape-following `join-info` and `join-imms` of the Hoon on the
concrete treap, to be stated where the arm is linked).  `pickT M` is `Ana.pickR M` at the keys `Ana.tkeyNat` (`pickT_eq_pickR`).

The route: `GRel` relates the restated function's `gen` to the model's (`new` and `folded` equal, `old` / `info` /
`imms` / `rev` by the relations of `proofs/Link/Restated/AliasRel.lean`), and one block keeps it
(`aliasBlockT_rel`) under the two invariants of the model's walk, `BrzInv` and `RevNodup`
(`proofs/Sound/Optimizer/OptAliasBrz.lean`).  The restated function reads the predecessors of a block as `tap:in` of
the set, the model as its list: the two are permutations (`preOf_perm`: the same members, no key twice on either
side), and the model's start, immediates, edges and parameter loop do not depend on the order up to `AInfoEq` / `ImmsEq`
(`aliasStart_perm`, `aliasStartImms_perm`, `aliasPars_edges_perm` of `proofs/Sound/Optimizer/OptAliasPerm.lean`), under
which the relations are closed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

variable {Map : Type → Type} [HoonMap Map] {M : Type → Type → Type} [Treap M] [TKey Nat] [TKey Noun]

/-! ## The predecessors -/

theorem mem_preOf {rev : M Nat (M Nat Unit)} {rev' : Nat → List Nat} (h : JugOf rev rev') (o x : Nat) :
    x ∈ preOf rev o ↔ x ∈ rev' o := by
  unfold preOf
  rw [← h o x]
  constructor
  · intro hx
    obtain ⟨⟨a, u⟩, hm, e⟩ := List.mem_map.1 hx
    have e' : a = x := e
    subst e'
    exact (Treap.mem_tap _ _ _).1 hm
  · intro hx
    exact List.mem_map.2 ⟨(x, ()), (Treap.mem_tap _ _ _).2 hx, rfl⟩

/-- **`tap:in` of the set of predecessors is a permutation of the model's list.** -/
theorem preOf_perm (hnd : ∀ s : M Nat Unit, ((Treap.tap s).map Prod.fst).Nodup) {rev : M Nat (M Nat Unit)}
    {rev' : Nat → List Nat} (h : JugOf rev rev') (hn : RevNodup rev') (o : Nat) : (preOf rev o).Perm (rev' o) :=
  perm_of_nodup (hnd _) (hn o) (mem_preOf h o)

theorem foldl_delJu_rel (o : Nat) : ∀ (js : List Jmp) {rev : M Nat (M Nat Unit)} {rev' : Nat → List Nat},
    JugOf rev rev' → RevNodup rev' →
      JugOf (js.foldl (fun acc j => delJuB acc j.there o) rev) (js.foldl (fun acc j => delJu acc j.there o) rev')
  | [], _, _, h, _ => h
  | j :: js, _, _, h, hn => foldl_delJu_rel o js (h.del hn j.there o) (revNodup_delJu hn j.there o)

/-! ## The state of the walk -/

/-- **The restated function's `gen` against the model's.** -/
structure GRel (gen : AGenT Map M) (g : AGen Map) : Prop where
  new : gen.new = g.new
  old : OldOf gen.old g.old
  info : MapFn InfoOf gen.info g.info
  imms : MapFn JugOf gen.imms g.imms
  rev : JugOf gen.rev g.rev
  folded : gen.folded = g.folded

theorem OptRel.bind2 {α β γ δ ε ζ : Type} {R : γ → δ → Prop} {Q : ε → ζ → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option δ} {F : γ → Option ε} {G : δ → Option ζ}
    (h : OptRel R (x.bind f) (y.bind g)) (hF : ∀ c d, R c d → OptRel Q (F c) (G d)) :
    OptRel Q (x.bind fun a => (f a).bind F) (y.bind fun b => (g b).bind G) := by
  have e1 : (x.bind fun a => (f a).bind F) = (x.bind f).bind F := by cases x <;> rfl
  have e2 : (y.bind fun b => (g b).bind G) = (y.bind g).bind G := by cases y <;> rfl
  rw [e1, e2]
  exact h.bind hF

/-- The parameter loop returns the parameters as they are and `gen` with new `info-local`. -/
def ParsR (gen : AGenT Map M) (par : List Nat) (imms : M Noun (M Nat Unit)) (rp : List Nat × AGenT Map M)
    (l' : AInfo) : Prop :=
  ∃ l, rp = (par, { gen with infoLocal := l, immsLocal := imms }) ∧ InfoOf l l'

section block

variable {ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M)}
  {jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit)}

/-- **One block of `topo`** on the restated function against the model. -/
theorem aliasBlockT_rel (hji : JoinLaw ji) (hjm : JoinImmsLaw jm)
    (hnd : ∀ s : M Nat Unit, ((Treap.tap s).map Prod.fst).Nodup) (nargs : Nat) (bl : Map Blob)
    {gen : AGenT Map M} {g : AGen Map} (h : GRel gen g) (hb : BrzInv g) (hn : RevNodup g.rev) (o : Nat) :
    OptRel GRel (aliasBlockT ji jm nargs bl gen o) (aliasBlock (pickT M) nargs bl g o) := by
  have hp : (preOf gen.rev o).Perm (g.rev o) := preOf_perm hnd h.rev hn o
  have he : preOf gen.rev o = [] ↔ g.rev o = [] :=
    ⟨fun e => by have hp' := hp; rw [e] at hp'; exact hp'.nil_eq.symm,
     fun e => by have hp' := hp; rw [e] at hp'; exact hp'.eq_nil⟩
  unfold aliasBlockT aliasBlock
  dsimp only
  by_cases hd : g.rev o = [] ∧ o ≠ 0
  · have hd' : preOf gen.rev o = [] ∧ o ≠ 0 := ⟨he.2 hd.1, hd.2⟩
    rw [ite_eq_left hd, ite_eq_left hd']
    cases HoonMap.get bl o with
    | none => trivial
    | some b => exact ⟨h.new, h.old, h.info, h.imms, foldl_delJu_rel o _ h.rev hn, rfl⟩
  · have hd' : ¬ (preOf gen.rev o = [] ∧ o ≠ 0) := fun c => hd ⟨he.1 c.1, c.2⟩
    rw [ite_eq_right hd, ite_eq_right hd']
    have hinfo : OptRel InfoOf
        (if preOf gen.rev o = [] then some (entryInfoT nargs)
          else aliasStartT ji gen.info gen.new o (preOf gen.rev o))
        (if g.rev o = [] then some (entryInfo nargs) else aliasStart g o (g.rev o)) := by
      by_cases c : g.rev o = []
      · rw [ite_eq_left c, ite_eq_left (he.2 c)]; exact entryInfoT_rel nargs
      · rw [ite_eq_right c, ite_eq_right (fun c' => c (he.1 c')), h.new]
        exact OptRel.rightR (R := InfoOf) (E := AInfoEq) (fun _ _ _ hab hbc => InfoOf.rightEq hab hbc)
          (aliasStartT_rel hji h.info hb o _) (aliasStart_perm g o hp)
    refine OptRel.bind hinfo fun inf inf' hinf => ?_
    have himms : OptRel JugOf (aliasStartImmsT jm gen.imms (preOf gen.rev o)) (aliasStartImms g (g.rev o)) :=
      OptRel.rightR (R := JugOf) (E := ImmsEq) (fun _ _ _ hab hbc => JugOf.rightEq hab hbc)
        (aliasStartImmsT_rel hjm h.imms _) (aliasStartImms_perm g hp)
    refine OptRel.bind himms fun imms imms' himm => ?_
    cases HoonMap.get bl o with
    | none => trivial
    | some b =>
      simp only [Option.bind_some]
      have hpars : OptRel (ParsR gen b.par imms)
          ((edgesOf gen.new o (preOf gen.rev o)).bind fun edges =>
            aliasParsT { gen with infoLocal := inf, immsLocal := imms } [] b.par edges)
          ((aliasEdges g o (g.rev o)).bind fun e => aliasPars g b.par e inf') := by
        refine OptRel.rightR (R := ParsR gen b.par imms) (E := AInfoEq)
          (fun a b c hab hbc => ?_) ?_ (aliasPars_edges_perm g o b.par hp (aInfoEq_equiv.refl inf'))
        · obtain ⟨l, e, hl⟩ := hab
          exact ⟨l, e, InfoOf.rightEq hl hbc⟩
        · rw [h.new]
          show OptRel (ParsR gen b.par imms) ((aliasEdges g o (preOf gen.rev o)).bind _)
            ((aliasEdges g o (preOf gen.rev o)).bind _)
          cases aliasEdges g o (preOf gen.rev o) with
          | none => trivial
          | some edges =>
            simp only [Option.bind_some]
            unfold aliasParsT
            refine OptRel.mapL (aliasParsB_rel h.info b.par [] edges hinf) fun r l' hr => ?_
            have e1 : r.1 = b.par := by simpa using hr.1
            exact ⟨r.2, by rw [e1, h.new], hr.2⟩
      refine OptRel.bind2 hpars fun rp loc0 hrp => ?_
      obtain ⟨l, rfl, hl⟩ := hrp
      dsimp only
      have hB : BRel (AGenT.body { gen with infoLocal := l, immsLocal := imms })
          { old := g.old, loc := loc0, imml := imms' } := ⟨h.old, hl, himm⟩
      refine OptRel.bind (aliasBodyT_rel _ hB b.body) fun rb rb' hrb => ?_
      obtain ⟨ops, gen3⟩ := rb
      obtain ⟨e1, st, e2, hst⟩ := hrb
      dsimp only at e1 e2
      subst e1 e2
      have hfin : OptRel FinR
          (aliasFinB st.old st.loc gen.rev gen.folded o b.fin)
          (aliasFin rb'.2.old rb'.2.loc g.rev g.folded o b.fin) :=
        aliasFinB_rel hst.old hst.loc h.rev hn h.folded o b.fin
      simp only [aliasFinT, Option.map_map]
      refine OptRel.map hfin fun r r' hr => ?_
      refine ⟨?_, hst.old, ?_, ?_, hr.2.1, hr.2.2⟩
      · show HoonMap.put gen.new o { par := b.par, body := rb'.1, fin := r.1 }
          = HoonMap.put g.new o { par := b.par, body := rb'.1, fin := r'.1 }
        rw [h.new, hr.1]
      · exact MapFn.put h.info o hst.loc
      · exact MapFn.put h.imms o hst.imml

/-- **The walk over `topo`** on the restated function against the model. -/
theorem aliasWalkT_rel (hji : JoinLaw ji) (hjm : JoinImmsLaw jm)
    (hnd : ∀ s : M Nat Unit, ((Treap.tap s).map Prod.fst).Nodup) (nargs : Nat) (bl : Map Blob) :
    ∀ (topo : List Nat) {gen : AGenT Map M} {g : AGen Map}, GRel gen g → BrzInv g → RevNodup g.rev →
      OptRel GRel (aliasWalkT ji jm nargs bl topo gen) (aliasWalk (pickT M) nargs bl topo g)
  | [], gen, g, h, _, _ => h
  | o :: topo, gen, g, h, hb, hn => by
    simp only [aliasWalkT, aliasWalk]
    exact OptRel.bindE (aliasBlockT_rel hji hjm hnd nargs bl h hb hn o) fun gen' g' _ hg' h' =>
      aliasWalkT_rel hji hjm hnd nargs bl topo h' (brzInv_block hb hg') (revNodup_block hn hg')

end block

/-! ## The start of the walk -/

/-- The gate of the fold in `revJugT`. -/
def revJugStep (rev : Map (List Nat)) (a : M Nat (M Nat Unit)) (k : Nat) : M Nat (M Nat Unit) :=
  match HoonMap.get rev k with
  | some l => Treap.put a k (Treap.silt l)
  | none => a

theorem revJugT_def [MapKeys Map] (rev : Map (List Nat)) :
    (revJugT rev : M Nat (M Nat Unit)) = (MapKeys.keys rev).foldl (revJugStep rev) Treap.empty := rfl

theorem get_revJugFold (rev : Map (List Nat)) (o : Nat) : ∀ (L : List Nat) (a : M Nat (M Nat Unit)),
    Treap.get (L.foldl (revJugStep rev) a) o
      = if o ∈ L ∧ (HoonMap.get rev o).isSome = true then (HoonMap.get rev o).map Treap.silt else Treap.get a o
  | [], a => by simp
  | x :: L, a => by
    rw [List.foldl_cons, get_revJugFold rev o L]
    by_cases hL : o ∈ L ∧ (HoonMap.get rev o).isSome = true
    · rw [ite_eq_left hL, ite_eq_left ⟨List.mem_cons_of_mem _ hL.1, hL.2⟩]
    · rw [ite_eq_right hL]
      unfold revJugStep
      by_cases e : x = o
      · subst e
        cases hx : HoonMap.get rev x with
        | none => simp
        | some l => simp [Treap.get_put]
      · have hc : ¬ (o ∈ x :: L ∧ (HoonMap.get rev o).isSome = true) := fun c =>
          hL ⟨(List.mem_cons.1 c.1).resolve_left (fun e' => e e'.symm), c.2⟩
        rw [ite_eq_right hc]
        cases HoonMap.get rev x with
        | none => rfl
        | some l =>
          dsimp only
          rw [Treap.get_put, ite_eq_right (fun e' => e e'.symm)]

/-- `(~(run by rev) (bake silt (list @uwoo)))` against the model's lists without duplicates. -/
theorem revJugT_rel [MapKeys Map] (rev : Map (List Nat)) :
    JugOf (revJugT rev : M Nat (M Nat Unit)) (fun o => dedupN ((HoonMap.get rev o).getD [])) := by
  intro o x
  show Treap.get (getJu (revJugT rev) o) x = some () ↔ x ∈ dedupN ((HoonMap.get rev o).getD [])
  unfold getJu
  rw [revJugT_def, get_revJugFold, Treap.get_empty]
  cases hg : HoonMap.get rev o with
  | none => simp [Treap.get_empty, dedupN]
  | some l =>
    have hk : o ∈ MapKeys.keys rev := (MapKeys.mem_keys rev o).2 (by rw [hg]; rfl)
    rw [ite_eq_left ⟨hk, rfl⟩]
    simp only [Option.map_some, Option.getD_some]
    rw [awr_dedup_mem]
    exact setOf_silt l x

theorem aliasInitT_rel [MapKeys Map] (rev : Map (List Nat)) :
    GRel (aliasInitT rev : AGenT Map M)
      { new := HoonMap.empty, old := id, info := fun _ => none, imms := fun _ => none,
        rev := fun o => dedupN ((HoonMap.get rev o).getD []), folded := false } :=
  ⟨rfl, OldOf.empty, MapFn.empty InfoOf, MapFn.empty JugOf, revJugT_rel rev, rfl⟩

/-! ## The refinement -/

/-- **The restated function of `+alias` equals the model function**, for joins under the two laws and a set whose
`tap` lists no key twice. -/
theorem aliasT_eq [MapKeys Map] {ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M)}
    {jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit)} (hji : JoinLaw ji)
    (hjm : JoinImmsLaw jm) (hnd : ∀ s : M Nat Unit, ((Treap.tap s).map Prod.fst).Nodup) (nargs : Nat)
    (bl : Map Blob) (rev : Map (List Nat)) (topo : List Nat) :
    aliasT ji jm nargs bl rev topo = aliasM (pickT M) nargs bl rev topo := by
  unfold aliasT aliasM
  have h := aliasWalkT_rel hji hjm hnd nargs bl topo (aliasInitT_rel (M := M) rev)
    (brzInv_empty fun p => HoonMap.get_empty p) (revNodup_init rev)
  revert h
  cases aliasWalkT ji jm nargs bl topo (aliasInitT rev) <;>
    cases aliasWalk (pickT M) nargs bl topo
      { new := HoonMap.empty, old := id, info := fun _ => none, imms := fun _ => none,
        rev := fun o => dedupN ((HoonMap.get rev o).getD []), folded := false } <;>
    simp only [OptRel, Option.map_some, Option.map_none]
  · exact fun _ => trivial
  · exact fun h => h.elim
  · exact fun h => h.elim
  · intro h
    rw [h.folded, h.new]

/-- The restated function's choice at the keys of the model equals the model function's `pickR`. -/
theorem pickT_eq_pickR : @pickT M _ Ana.tkeyNat = Ana.pickR M := rfl

end Link
end Formalization

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler

/-- The third condition of `aliasT_eq` at the treap of the pill link (`FinMap`, registers keyed by
`csTKeyNat`): `tap` lists no key twice. -/
theorem finMap_tap_nodup (s : FinMap Nat Unit) : ((Treap.tap s).map Prod.fst).Nodup := cs_tap_nodup s

end Link
end Formalization
