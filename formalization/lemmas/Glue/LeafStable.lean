import lemmas.Glue.Assemble16
import lemmas.Compiler.CompJetRoot
import lemmas.Compiler.PokeLinkOtherModel
import lemmas.Ska.SccLoopSoftTry

/-!
# The leaves `jetRoot`, `fast`, `jets`, `stable` of `CompLeaves16` (track A)

Each theorem fills one field of `CompLeaves16` (`Glue/Assemble16.lean`), at the reached states
`I14`, from the leaves that remain, all small named `Prop`s:

* `jetRoot16_of`: from the route (`Ar.jetRoot = jetRootP`) and P's `PGood9` at every reached
  state (`jets-hot = ~`): the branch is dead (`jetRoot_none_reach`).  No new leaf.
* the one transfer lemma, `refR_sameO_of_ref0`: where the no-ring reference `ref0` of two states
  agrees at a bell, the ring reference `refR` of the first gives that of the second up to
  `SameO` (K's `refDHR_rel` on both sides, H's `OptRing` on the uniform forms of K's `uniR`,
  both by track R2's theorem `ringLeaves`: no `RingLeaves` hypothesis and no `InvK` since G6);
  `cacheOKR_move`: the cache invariant carries to a sub-cache at a state to which the reference
  moves (`RefMoves`; for `refR` at a new jets noun, `refR_jets_moves`).  `jetRoot16_of`,
  `fast16_of`, `jets16_of` are over the reference (`gap17`'s is the soft `refS`,
  `Glue/RefSoft.lean`).
* the leaves on `D` (owner G, who picks `D`): `PiecesEq` (the ring-erased env, `inl`, `ord`,
  `bake` of `D` agree at a bell between two states); **`RingBlindD`**: at `jets-hot = ~` they do
  not depend on the jets noun (at the bells of an `InvK` table) (the Hoon: `+inlined` and the compile read `call.cole` only
  through `(biff (~(get by cole) c) ~(get by jets-hot))`, `~` at `jets-hot = ~`, and through
  the rings, which `noRing` erases); **`StableDR`**: `+ska-poke` keeps them at the old bells.
* the leaves on the arms: **`FastSub`** (owner P, `%fast`: every cached form after the poke was
  cached before: the four maps are kept, or all emptied when `call.cole` changed, Hoon lines
  9637 to 9668), a theorem from the route's model `fastPokeP` (P): `fastSub_of`; `%jets` is
  the route's model `jetsPokeP` (P), which keeps the cache.
* **`SndFrame`** (owner Q): `+sound` of the new table answers as the old one on the old hinted
  nomms (`mono`) and, since G7 (2026-12-01), on the nomms `+inlined` gives for the old bells
  (`nary`: the n-ary soft model reads `+sound` at the branches of a `%6`).
* `fast16_of`, `jets16_of` (from `RingBlindD`), `stable16_of` (from `StableDR`, `SndFrame`, and
  the code table that `+ska-poke` only extends: `anaArmP_realOf_old`).

Checked on the real compiler (`tools/hoon/stable.hoon`, 50 pokes): `stable` exact on 1,394
pairs, `jets` up to rings only (cached `%jmp`, fresh `%jmf`), `fast` kept or emptied.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## `jetRoot` -/

/-- **The field `jetRoot` of `CompLeaves16`**: dead at reached states (`jets-hot = ~`). -/
theorem jetRoot16_of {Ar : ArmsP} {ref : Ref FinMap (TreapMap mugF) Noun Noun} {Cls : Straight (TreapMap mugF) → Prop}
    (hJ : Ar.jetRoot = jetRootP) (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) :
    ∀ (st : PSt) s f r out, I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r →
      InvB libP st.long → Ar.jetRoot r.2.2.1 st.hot r.1 = some out →
      out.nargs = 1 ∧ out.need = NeedOrd.this ∧
        ContractFwd libP (refN Ar ref r.2.1 r.2.2.1 st.hot) s f [s] out ∧
        ContractBwd libP (refN Ar ref r.2.1 r.2.2.1 st.hot) s f [s] out := by
  intro st s f r out hi _ _ h
  rw [jetRoot_none_reach hJ hG hi.1 r.2.2.1 r.1] at h
  simp at h

/-! ## The transfer up to rings -/

/-- **The ring-erased pieces of `D` at a bell agree between two states.** -/
structure PiecesEq (D : CompData FinMap (TreapMap mugF) Noun Noun) (L : LongB FinMap) (j h : Noun)
    (L' : LongB FinMap) (j' h' : Noun) (b : Bell) : Prop where
  env : ∀ m, (D.env L j h b m).noRing = (D.env L' j' h' b m).noRing
  inl : D.inl L j h b = D.inl L' j' h' b
  ord : D.ord L j h b = D.ord L' j' h' b
  bake : D.bake L j h b = D.bake L' j' h' b
  pes : D.pes L j h b = D.pes L' j' h' b

/-- `refR` answers only at bells of the table. -/
theorem refR_realOf {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {m : Bool} {x : Straight (TreapMap mugF)} (hx : refR D L j h b m = some x) : ∃ nb, realOf L.code b = some nb := by
  cases e : realOf L.code b with
  | some nb => exact ⟨nb, rfl⟩
  | none =>
    exfalso
    cases m with
    | true => simp [refR, refDHR, e] at hx
    | false =>
      simp only [refR, refDHR, Bool.false_eq_true, if_false] at hx
      split at hx <;> simp_all

/-- **Leaf (G, on `D`): at `jets-hot = ~` the ring-erased pieces of `D` do not depend on the jets
noun.** -/
def RingBlindD (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop :=
  ∀ (L : LongB FinMap) (j j' : Noun) (b : Bell) (nb : Nomm), InvK libP L → realOf L.code b = some nb →
    PiecesEq D L j (A 0) L j' (A 0) b

/-- **`ref0` agrees where the table's nomm, `D`'s pieces and `+sound` (on hinted nomms) do.** -/
theorem ref0_eq_of {D : CompData FinMap (TreapMap mugF) Noun Noun} {L L' : LongB FinMap} {j h j' h' : Noun}
    {b : Bell} (hr : realOf L'.code b = realOf L.code b) (hP : PiecesEq D L j h L' j' h' b)
    (hS : ∀ nm env, realOf L.code b = some nm → nm.noHint = false →
      Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env (snP L') nm = Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env (snP L) nm)
    (m : Bool) : ref0 D L j h b m = ref0 D L' j' h' b m := by
  cases m with
  | true =>
    simp only [ref0, refDH, if_true, noRingD, hr, hP.env true]
    cases e : realOf L.code b with
    | none => simp
    | some nm =>
      simp only [Option.bind_some]
      by_cases hh : nm.noHint = true
      · exact (Comp.finishLUCH_eq _ _ hh).trans (Comp.finishLUCH_eq _ _ hh).symm
      · exact (hS nm _ e (by simpa using hh)).symm
  | false =>
    obtain ⟨less, fol⟩ := b
    cases less with
    | mk cape data =>
      simp only [ref0, refDH, refD, Bool.false_eq_true, if_false, noRingD, hr, hP.env false, hP.inl, hP.ord, hP.bake]
    | _ => simp only [ref0, refDH, refD, Bool.false_eq_true, if_false]

/-- **The transfer without the optimizer** (track O2, 2026-12-05): where `ref0` agrees, `refR` of
the first state gives that of the second, both with uniform rings and both `RingSameN` to the ONE
`ref0` form, itself uniform (K's `refDHR_rel` on both sides, K's `uniR`, `uni0`).  No fact of `+optimize` is read. -/
theorem refR_some_of_ref0 {D : CompData FinMap (TreapMap mugF) Noun Noun}
    {L L' : LongB FinMap} {j h j' h' : Noun} (hK : InvB libP L)
    (hK' : InvB libP L') {b : Bell} {m : Bool} (he : ref0 D L j h b m = ref0 D L' j' h' b m)
    {x : Straight (TreapMap mugF)} (hx : refR D L j h b m = some x) :
    ∃ x' s0, refR D L' j' h' b m = some x' ∧ ref0 D L j h b m = some s0 ∧ RingUniform x ∧ RingUniform x' ∧
      RingUniform s0 ∧ RingSameN x s0 ∧ RingSameN x' s0 := by
  have hL := ringLeaves CSet libP D snP fun _ _ _ => True
  obtain ⟨s0, e0, hs⟩ := ringRel_some (refDHR_rel hL hK trivial b m) hx
  have e0' : refDH CSet (noRingD D) snP L' j' h' b m = some s0 := he.symm.trans e0
  have h1 := refDHR_rel (S := CSet) hL hK' trivial (jets := j') (hot := h') b m
  cases e1 : refDHR CSet D snP L' j' h' b m with
  | none =>
    rw [e1, e0'] at h1
    exact absurd h1 (by simp [Comp.RingRel])
  | some x' =>
    obtain ⟨s1, e1', hs'⟩ := ringRel_some h1 e1
    rw [e0'] at e1'
    cases e1'
    exact ⟨x', s0, e1, e0, hL.uniR _ _ _ _ _ _ hK trivial hx, hL.uniR _ _ _ _ _ _ hK' trivial e1,
      hL.uni0 _ _ _ _ _ _ hK trivial e0, hs, hs'⟩

/-- **The transfer**: where `ref0` agrees, `refR` of the first state gives that of the second up
to `SameO` (`refR_some_of_ref0`, then statement (R) through the ONE `ref0` form, `sameO_of_ref`:
track O3, 2026-12-05; until then H's `OptRing`).  `h0`: the `ref0` form of the first state has no
`%lti` end and is in `OptTotal` (`refTotal_on` at the tables of the classes). -/
theorem refR_sameO_of_ref0 {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun}
    (hop : Ar.optimize = optimizeP) {L L' : LongB FinMap} {j h j' h' : Noun} (hK : InvB libP L)
    (hK' : InvB libP L') {b : Bell} {m : Bool} (he : ref0 D L j h b m = ref0 D L' j' h' b m)
    {x : Straight (TreapMap mugF)} (hx : refR D L j h b m = some x)
    (h0 : ∀ s0, ref0 D L j h b m = some s0 → NoLti s0.blocks ∧ OptTotal s0) :
    ∃ x', refR D L' j' h' b m = some x' ∧ SameO Ar x x' := by
  obtain ⟨x', s0, e1, e0, hu, hu', u0, hs, hs'⟩ := refR_some_of_ref0 hK hK' he hx
  obtain ⟨l0, t0⟩ := h0 s0 e0
  exact ⟨x', e1, sameO_of_ref hop hu hu' u0 hs hs' l0 t0⟩

/-- **A reference moves from one state to another up to `SameO`** at every bell where it
answers. -/
def RefMoves (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (L : LongB FinMap) (j h : Noun)
    (L' : LongB FinMap) (j' h' : Noun) : Prop :=
  ∀ b m x, ref L j h b m = some x → ∃ x', ref L' j' h' b m = some x' ∧ SameO Ar x x'

/-- **The cache invariant carries to a sub-cache** at a state to which the reference moves. -/
theorem cacheOKR_move {Ar : ArmsP} {ref : Ref FinMap (TreapMap mugF) Noun Noun} {L L' : LongB FinMap} {j h j' h' : Noun}
    (hmv : RefMoves Ar ref L j h L' j' h') {c c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hsub : (∀ b s, Treap.get c'.mono b = some s → Treap.get c.mono b = some s) ∧
      ∀ b s, Treap.get c'.nary b = some s → Treap.get c.nary b = some s)
    (hc : CacheOKR Ar ref L j h c) : CacheOKR Ar ref L' j' h' c' := by
  have mv : ∀ b m s, (∃ x, ref L j h b m = some x ∧ SameO Ar s x) →
      ∃ x', ref L' j' h' b m = some x' ∧ SameO Ar s x' := by
    intro b m s ⟨x, hx, hsx⟩
    obtain ⟨x', hx', hxx⟩ := hmv b m x hx
    exact ⟨x', hx', sameO_trans hsx hxx⟩
  exact ⟨fun b s hs => mv b true s (hc.1 b s (hsub.1 b s hs)),
    fun b s hs => mv b false s (hc.2 b s (hsub.2 b s hs))⟩

/-- At `jets-hot = ~`, `ref0` does not depend on the jets noun where `refR` answers. -/
theorem ref0_jets {D : CompData FinMap (TreapMap mugF) Noun Noun} (hB : RingBlindD D) {L : LongB FinMap}
    (hK : InvK libP L) (j j' : Noun) (b : Bell) (m : Bool) (x : Straight (TreapMap mugF))
    (hx : refR D L j (A 0) b m = some x) : ref0 D L j (A 0) b m = ref0 D L j' (A 0) b m :=
  have ⟨nb, hnb⟩ := refR_realOf hx
  ref0_eq_of rfl (hB L j j' b nb hK hnb) (fun _ _ _ _ => rfl) m

/-- **At `jets-hot = ~`, `refR` moves to any jets noun** (`RingBlindD`, K's `RingRel`, statement
(R) from the facts `h0` of the `ref0` forms at the first jets noun). -/
theorem refR_jets_moves {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} (hB : RingBlindD D)
    (hop : Ar.optimize = optimizeP) {L : LongB FinMap} (hK : InvK libP L) (j j' : Noun)
    (h0 : ∀ b m s0, ref0 D L j (A 0) b m = some s0 → NoLti s0.blocks ∧ OptTotal s0) :
    RefMoves Ar (refR D) L j (A 0) L j' (A 0) := fun b m x hx =>
  refR_sameO_of_ref0 hop hK.1 hK.1 (ref0_jets hB hK j j' b m x hx) hx (h0 b m)

/-! ## `fast` and `jets` -/

/-- **Leaf (P, `%fast`): every cached form after the poke was cached before** (Hoon: `nary`,
`mono`, `inl`, `sure` are kept, or all set to `~` when `call.cole` changed). -/
def FastSub (Ar : ArmsP) : Prop :=
  ∀ (st : PSt) rs p r, Ar.fastPoke st rs p = some r →
    (∀ b s, Treap.get r.2.mono b = some s → Treap.get st.cache.mono b = some s) ∧
      ∀ b s, Treap.get r.2.nary b = some s → Treap.get st.cache.nary b = some s

/-- **`FastSub` from the route's model of `%fast`** (P's `fastPokeP_sub`). -/
theorem fastSub_of {Ar : ArmsP} (h : Ar.fastPoke = fastPokeP) : FastSub Ar := by
  intro st rs p r e
  rw [h] at e
  exact fastPokeP_sub st rs p r e

/-- **The field `fast` of `CompLeaves16`**, at any reference that moves to any jets noun at
`jets-hot = ~` (`refR D` by `refR_jets_moves`), FROM THE JETS NOUN OF A REACHED STATE (G6). -/
theorem fast16_of {Ar : ArmsP} {ref : Ref FinMap (TreapMap mugF) Noun Noun} {Cls : Straight (TreapMap mugF) → Prop}
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) (hF : FastSub Ar)
    (hmv : ∀ st : PSt, I14 st → ∀ rs p r, Ar.fastPoke st rs p = some r →
      RefMoves Ar ref st.long st.jets (A 0) st.long r.1 (A 0)) :
    ∀ st rs p r, I14 st → Ar.fastPoke st rs p = some r →
      CacheOKR Ar ref st.long st.jets st.hot st.cache → CacheOKR Ar ref st.long r.1 st.hot r.2 := by
  intro st rs p r hi h hc
  have hh := reach_hotEmpty Cls hG st hi.1
  rw [hh] at hc ⊢
  exact cacheOKR_move (hmv st hi rs p r h) (hF st rs p r h) hc

/-- **The field `jets` of `CompLeaves16`**, on the route's model of `%jets` (`jetsPokeP`: the
cache kept, `jets-hot := ~`, the settled jets noun), at any reference that moves to any jets
noun at `jets-hot = ~` (`refR D` by `refR_jets_moves`), from the jets noun of a reached state. -/
theorem jets16_of {Ar : ArmsP} {ref : Ref FinMap (TreapMap mugF) Noun Noun} {Cls : Straight (TreapMap mugF) → Prop}
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) (hJ : Ar.jetsPoke = jetsPokeP flagsOf)
    (hmv : ∀ st : PSt, I14 st → ∀ j' : Noun, RefMoves Ar ref st.long st.jets (A 0) st.long j' (A 0)) :
    ∀ st p r, I14 st → ¬ JetsOvum (Ovum.jets p) → Ar.jetsPoke st p = some r →
      CacheOKR Ar ref st.long st.jets st.hot st.cache → CacheOKR Ar ref st.long r.2.1 r.2.2.1 r.2.2.2 := by
  intro st p r hi _ h hc
  have hh := reach_hotEmpty Cls hG st hi.1
  rw [hJ, jetsPokeP] at h
  split at h
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hh] at hc
    exact cacheOKR_move (hmv st hi q.2) ⟨fun _ _ hs => hs, fun _ _ hs => hs⟩ hc
  · exact absurd h (by simp)

/-! ## `stable` -/

/-- **`+ska-poke` only adds to the code table** (P's `anaArmP`, Q's `addCode_get`). -/
theorem anaArmP_realOf_old {R : Type} {env : Env R} {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat}
    {regOf : Noun → R} {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    {s f j h : Noun} {L : LongB FinMap} {r : Bell × LongB FinMap × Noun × Noun}
    (e : anaArmP env jet fold frozen fuel bf regOf jetsOf newOf s f L j h = some r) {b : Bell} {nb : Nomm}
    (hb : realOf L.code b = some nb) : realOf r.2.1.code b = some nb := by
  cases f with
  | atom _ => simp [anaArmP] at e
  | cell f1 f2 =>
    simp only [anaArmP, Option.map_eq_some_iff] at e
    obtain ⟨⟨rb, L', reg'⟩, hk, rfl⟩ := e
    unfold skaPokeB at hk
    obtain ⟨q, -, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨bg, -, e⟩ := Option.map_eq_some_iff.1 hk
    cases e
    simp only
    rw [realOf_add, hb]

/-- **Leaf (G, on `D`): `+ska-poke` keeps the ring-erased pieces of `D` at the old bells.** -/
def StableDR (Ar : ArmsP) (D : CompData FinMap (TreapMap mugF) Noun Noun) : Prop :=
  ∀ (st : PSt) s f r b nb, I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r → realOf st.long.code b = some nb →
    PiecesEq D st.long st.jets st.hot r.2.1 r.2.2.1 st.hot b

/-- **Leaf (Q): `+sound` of the table after `+ska-poke` answers as before where the compiles of
an old bell read it** (the frame of `snP`: the poke only adds entries, and `+sound` of a nomm
reads the nomms of the bells it calls, which for an old bell are old).  Two clauses, one per
finisher that reads `+sound`:
* `mono`: the hinted whole-subject model `finishLUCH` on the table's hinted nomm of an old bell;
* `nary` (G7, 2026-12-01): the n-ary soft model `finishLFCS2` on the nomm `inl` gives for an old
  bell (`D.inl`, the model of `+inlined`; the run asks `+sound` at the branches of a `%6` under
  `%next`), at every environment, shape and finish.
Not proved as "`snP` agrees pointwise": no congruence of the runs in `snd` exists yet. -/
structure SndFrame (Ar : ArmsP) (inl : LongB FinMap → Noun → Noun → Bell → Option Nomm) : Prop where
  mono : ∀ (st : PSt) s f r b nm (env : Comp.CallEnv), I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r →
    realOf st.long.code b = some nm → nm.noHint = false →
      Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env (snP r.2.1) nm = Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env (snP st.long) nm
  nary : ∀ (st : PSt) s f r b nb nm (env : Comp.CallEnv) (ord : NeedOrd) (cape : Cape)
      (bake : Comp.Need → Comp.Need × List (Nat × Noun)) (pes : Option (Bell × NeedOrd)),
    I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r → realOf st.long.code b = some nb →
    inl st.long st.jets st.hot b = some nm →
      Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP r.2.1) TreapMap.tap nm ord cape bake pes =
        Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape bake pes

/-- **The field `stable` of `CompLeaves16`.** -/
theorem stable16_of {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hD : StableDR Ar D) (hS : SndFrame Ar D.inl) :
    ∀ (st : PSt) s f r b m x, I14 st → Ar.skaPoke s f st.long st.jets st.hot = some r →
      InvB libP st.long → (∀ s0, ref0 D st.long st.jets st.hot b m = some s0 → NoLti s0.blocks ∧ OptTotal s0) →
      refR D st.long st.jets st.hot b m = some x →
        ∃ x', refR D r.2.1 r.2.2.1 st.hot b m = some x' ∧ SameO Ar x x' := by
  intro st s f r b m x hi hp _ h0 hx
  obtain ⟨nb, hnb⟩ := refR_realOf hx
  have hp' := hp
  rw [hR.skaPoke] at hp'
  have hr : realOf r.2.1.code b = realOf st.long.code b := by rw [anaArmP_realOf_old hp' hnb, hnb]
  have he := ref0_eq_of (j := st.jets) (h := st.hot) (j' := r.2.2.1) (h' := st.hot) hr
    (hD st s f r b nb hi hp hnb) (fun nm env e hh => hS.mono st s f r b nm env hi hp e hh) m
  exact refR_sameO_of_ref0 hR.optimize hi.2.1 (invK_ana14 hR.skaPoke s f _ _ _ r hi.2 hp).1 he hx h0

end Glue
end SkaModel
end Formalization
