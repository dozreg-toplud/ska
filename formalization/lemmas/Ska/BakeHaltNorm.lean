import lemmas.Ska.BakeHalt

/-!
# The worklist of `+bake-graph` ends with no tie hypothesis (track Q, README Gaps 31.7)

The pill's `+bake-graph` gives a bell that is not fixed (jetted, root) and not
frozen the NORMAL floor `(norm-sock less.c)` (commit 59ea2b06, lines about 1804
and 1810 of `desk/lib/nock-compilation.hoon`), and `bakeOf` (`Bake.lean`) is
that: so the model's worklist `bakeLoop` is the fixed one.  Before that commit
the floor was the raw `less.c`, and a bell could TIE (change its bake to one
with the same nouns: `tools/hoon/bakehalt-tie.hoon` with `bakehalt_lib.py
--unfix`, three ties in one poke); on the pill's library the same driver has
none.

* **No tie** (`touchStep_noTie`): under `NInv` (a fixed bell's bake is
  `less.c`, every other bake but the root's is `Canon`), a change of a bake
  that had one is a strict loss.  A fixed bell's bake never changes once set
  (`rebakeG` of `less.c` against `less.c` keeps it), and two `Canon` bakes with
  the same nouns are equal (`canon_ext`), so a change is a change of nouns,
  and a change of nouns is a loss (`rebakeG_grows`).
* `NInv` holds at the start and every step keeps it (`bakeStep_nInv`).
* **The end** (`bakeLoop_halts_of_dropsAt`, `bakeHalts_of_drops`,
  `bakeEnds_of_drops`): `BakeDrops` asks, per poke, a finite `U` that holds
  every bell whose bake changes, an old bake with a noun (c), and every step
  returning into `Rs` (b); "not a tie", which `TouchOK` of `BakeHalt.lean`
  has, is proved.
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Bake

variable {M : Type → Type → Type} [Treap M]

theorem huge_self_some (s : Sock) : So.huge s s = some true := by
  cases s with
  | void => rfl
  | mk c d => exact hugeMk_self c d

theorem rebakeG_self {s : Sock} {g : Nat} : rebakeG s (some s) g = some (s, g) := by
  simp [rebakeG, huge_self_some]

/-- A rebake of a normal bake is normal (`rebakeG_canon` at `less.c := bake`). -/
theorem canon_of_rebakeG {bake s : Sock} {old : Option Sock} {g g' : Nat} (hb : Canon bake)
    (h : rebakeG bake old g = some (s, g')) : Canon s :=
  (rebakeG_canon (lessc := bake) (Or.inr hb) h).elim (fun e => e ▸ hb) id

/-! ## No tie -/

/-- A bell is fixed at its touches exactly when the bakes are frozen or it
is jetted (the root is never rebaked). -/
def bakeFixed (E : BEnv M) (c : Bell) : Bool := E.frozen || E.jetted c

/-- **The invariant of the fixed worklist**: only the root and jetted bells
are fixed, a fixed bell's bake is its code requirement, every other bake
but the root's is `Canon` (the normal form), and every bake is `BakeOK`
(its code requirement, or under it with a noun). -/
structure NInv (E : BEnv M) (st : BSt M) : Prop where
  fix : ∀ c, Treap.has st.fix c = true → c = E.root ∨ E.jetted c = true
  bak : ∀ c s, Treap.get st.bak c = some s → c ≠ E.root →
    (bakeFixed E c = true → s = c.less) ∧ (bakeFixed E c = false → Canon s)
  ok : ∀ c s, Treap.get st.bak c = some s → BakeOK c.less s

theorem nInv_init (E : BEnv M) : NInv E (bakeInit E) where
  fix c h := by
    left
    simp only [bakeInit, Treap.has, Treap.get_put] at h
    split at h
    · assumption
    · simp [Treap.get_empty] at h
  bak c s h hc := by
    simp only [bakeInit, Treap.get_put, if_neg hc, Treap.get_empty] at h
    cases h
  ok c s h := by
    simp only [bakeInit, Treap.get_put, Treap.get_empty] at h
    split at h
    · rename_i e; cases h; subst e; exact Or.inl rfl
    · cases h

theorem fixed_flag {E : BEnv M} {st : BSt M} (hI : NInv E st) {c : Bell} (hc : c ≠ E.root) :
    (E.frozen || Treap.has (if E.jetted c then Treap.put st.fix c () else st.fix) c) = bakeFixed E c := by
  unfold bakeFixed
  cases hj : E.jetted c
  · simp only [Bool.false_eq_true, if_false, Bool.or_false]
    cases hh : Treap.has st.fix c
    · simp
    · rcases hI.fix c hh with h | h
      · exact absurd h hc
      · rw [hj] at h; cases h
  · simp only [if_true, Bool.or_true]
    simp [Treap.has, Treap.get_put]

/-- **A touch keeps the invariant.** -/
theorem touchStep_nInv {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)} {c : Bell}
    {ch ch' : List Bell} {st st' : BSt M} (hI : NInv E st)
    (h : touchStep E cur new (some (ch, st)) c = some (ch', st')) : NInv E st' := by
  obtain ⟨_, hfix, hcase⟩ := touchStep_cases h
  refine ⟨fun c' h' => ?_, fun c' s h' hc' => ?_, fun c' s h' => ?_⟩
  · rw [hfix] at h'
    split at h'
    · exact hI.fix c' h'
    · split at h'
      · rename_i _ hj
        simp only [Treap.has, Treap.get_put] at h'
        split at h'
        · rename_i e; subst e; exact Or.inr hj
        · exact hI.fix c' h'
      · exact hI.fix c' h'
  · rcases hcase with ⟨_, hbak, _⟩ | ⟨hc, _, bake, bake', g, g', rfl, hbo, hre, hcase⟩
    · rw [hbak] at h'; exact hI.bak c' s h' hc'
    · rcases hcase with ⟨_, hbak, _⟩ | ⟨_, hbak, _⟩
      · rw [hbak] at h'; exact hI.bak c' s h' hc'
      · rw [hbak, Treap.get_put] at h'
        split at h'
        · rename_i e; subst e
          cases h'
          rw [fixed_flag hI hc] at hbo
          constructor
          · intro hf
            rw [hf] at hbo
            simp only [bakeOf, if_true, Option.some.injEq] at hbo
            subst hbo
            cases ho : Treap.get st.bak c' with
            | none => rw [ho] at hre; simp only [rebakeG, Option.some.injEq, Prod.mk.injEq] at hre; exact hre.1.symm
            | some o =>
              rw [ho] at hre
              have := (hI.bak c' o ho hc).1 hf
              subst this
              rw [rebakeG_self] at hre
              simp only [Option.some.injEq, Prod.mk.injEq] at hre
              exact hre.1.symm
          · intro hf
            rw [hf] at hbo
            exact canon_of_rebakeG ((bakeOf_canon hbo).2 rfl) hre
        · exact hI.bak c' s h' hc'
  · rcases hcase with ⟨_, hbak, _⟩ | ⟨_, _, bake, bake', g, g', -, hbo, hre, hcase⟩
    · rw [hbak] at h'; exact hI.ok c' s h'
    · rcases hcase with ⟨_, hbak, _⟩ | ⟨_, hbak, _⟩
      · rw [hbak] at h'; exact hI.ok c' s h'
      · rw [hbak, Treap.get_put] at h'
        split at h'
        · rename_i e; subst e; cases h'
          exact rebakeG_ok (bakeOf_ok hbo) (fun o ho => hI.ok _ o ho) hre
        · exact hI.ok c' s h'

/-- **No tie under the normal floor**: when a touch changes the bake of a
bell that had one, the new bake does not keep all the nouns of the old one. -/
theorem touchStep_noTie {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)} {c : Bell}
    {ch ch' : List Bell} {st st' : BSt M} (hI : NInv E st)
    (h : touchStep E cur new (some (ch, st)) c = some (ch', st')) (hne : ch' ≠ ch)
    {o : Sock} (ho : Treap.get st.bak c = some o) : ∀ s, Treap.get st'.bak c = some s → ¬ Sub s o := by
  obtain ⟨_, _, hcase⟩ := touchStep_cases h
  rcases hcase with ⟨_, _, hch⟩ | ⟨hc, _, bake, bake', g, g', rfl, hbo, hre, hcase⟩
  · exact absurd hch hne
  rcases hcase with ⟨_, _, hch⟩ | ⟨hchg, hbak, _⟩
  · exact absurd hch hne
  intro s hs hsub
  rw [hbak, Treap.get_put, if_pos rfl] at hs
  cases hs
  rw [ho] at hre hchg
  have hne' : bake' ≠ o := fun e => hchg (by rw [e])
  rw [fixed_flag hI hc] at hbo
  cases hf : bakeFixed E c
  · rw [hf] at hbo
    exact hne' (canon_ext (canon_of_rebakeG ((bakeOf_canon hbo).2 rfl) hre) ((hI.bak c o ho hc).2 hf) hsub
      (rebakeG_grows hre))
  · rw [hf] at hbo
    simp only [bakeOf, if_true, Option.some.injEq] at hbo
    subst hbo
    have := (hI.bak c o ho hc).1 hf
    subst this
    rw [rebakeG_self] at hre
    simp only [Option.some.injEq, Prod.mk.injEq] at hre
    exact hne' hre.1.symm

/-! ## The old bake has a noun -/

/-- A bake that is not fixed, of a bell whose code requirement is `%void`, is
`%void`: the floor is `norm-sock ~`, and `+huge:so ~ both` says no unless
`both` is `%void`. -/
theorem bakeOf_void {ks : List Sock} {s : Sock} (h : bakeOf false Sock.void ks = some s) : s = Sock.void := by
  unfold bakeOf at h
  simp only [Bool.false_eq_true, if_false] at h
  split at h
  · simp only [normSockH, Option.some.injEq] at h; exact h.symm
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨both, _, hv, hh, h⟩ := h
    cases both with
    | void =>
      simp only [So.huge, Option.some.injEq] at hh; subst hh
      simp only [if_true, Option.some.injEq] at h; exact h.symm
    | mk c d =>
      simp only [So.huge, Option.some.injEq] at hh; subst hh
      simp only [Bool.false_eq_true, if_false, normSockH, Option.some.injEq] at h; exact h.symm

/-- **The old bake of a bell whose bake changes has a noun** (under `NInv`):
the bell is not fixed (a fixed bake never changes), so its old bake is
`Canon` and `BakeOK`; a `Canon` sock that is not `%void` has its own data
as a noun, and a `%void` bake is the code requirement `%void`, whose bake
stays `%void` (`bakeOf_void`). -/
theorem touchStep_old_fits {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)} {c : Bell}
    {ch ch' : List Bell} {st st' : BSt M} (hI : NInv E st)
    (h : touchStep E cur new (some (ch, st)) c = some (ch', st')) (hne : ch' ≠ ch)
    {o : Sock} (ho : Treap.get st.bak c = some o) : ∃ x, Fits o x := by
  obtain ⟨_, _, hcase⟩ := touchStep_cases h
  rcases hcase with ⟨_, _, hch⟩ | ⟨hc, _, bake, bake', g, g', rfl, hbo, hre, hcase⟩
  · exact absurd hch hne
  rcases hcase with ⟨_, _, hch⟩ | ⟨hchg, _, _⟩
  · exact absurd hch hne
  rw [ho] at hre hchg
  have hne' : bake' ≠ o := fun e => hchg (by rw [e])
  rw [fixed_flag hI hc] at hbo
  cases hf : bakeFixed E c
  · rw [hf] at hbo
    rcases hI.ok c o ho with e | ⟨_, hx⟩
    · cases o with
      | void =>
        rw [← e] at hbo
        have hb := bakeOf_void hbo
        subst hb
        rw [rebakeG_self] at hre
        simp only [Option.some.injEq, Prod.mk.injEq] at hre
        exact absurd hre.1.symm hne'
      | mk cc dd => exact ⟨dd, canon_self ((hI.bak c _ ho hc).2 hf)⟩
    · exact hx
  · rw [hf] at hbo
    simp only [bakeOf, if_true, Option.some.injEq] at hbo
    subst hbo
    have := (hI.bak c o ho hc).1 hf
    subst this
    rw [rebakeG_self] at hre
    simp only [Option.some.injEq, Prod.mk.injEq] at hre
    exact absurd hre.1.symm hne'

/-! ## The step of the fixed worklist -/

/-- `TouchOK` without what `NInv` gives (an old bake with a noun, not a
tie): a touched callee whose bake changes is a bell of `U`. -/
def TouchW (E : BEnv M) (U : List Bell) (cur : Bell) (new : M Bell (List Sock)) (st : BSt M) (c : Bell) : Prop :=
  ∀ ch ch' st', touchStep E cur new (some (ch, st)) c = some (ch', st') → ch' ≠ ch → c ∈ U

/-- `TouchW` at every callee of a fold of `touchStep`. -/
def FoldW (E : BEnv M) (U : List Bell) (cur : Bell) (new : M Bell (List Sock)) :
    List Bell → List Bell × BSt M → Prop
  | [], _ => True
  | c :: l, (ch, st) => TouchW E U cur new st c ∧
      ∀ r, touchStep E cur new (some (ch, st)) c = some r → FoldW E U cur new l r

/-- The fold of a step from `st` at `cur` satisfies `P` (`FoldOK E U cur` or
`FoldW E U cur`), for the sites and the `new` it computes. -/
def StepFold (P : M Bell (List Sock) → List Bell → List Bell × BSt M → Prop) (E : BEnv M) (cur : Bell)
    (st : BSt M) : Prop :=
  ∀ sites new, sitesOf E st cur = some sites → sites.foldl (newStep E.vars) (some Treap.empty) = some new →
    P new ((Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst)
      ([], { st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) })

/-- **`TouchOK` from membership in `U`**: under `NInv`, the old bake has a
noun and the change is not a tie. -/
theorem touchOK_of_W {E : BEnv M} {U : List Bell} {cur : Bell} {new : M Bell (List Sock)} {st : BSt M} {c : Bell}
    (hI : NInv E st) (hw : TouchW E U cur new st c) : TouchOK E U cur new st c := by
  intro ch ch' st' h hne
  refine ⟨hw ch ch' st' h hne, ?_⟩
  cases ho : Treap.get st.bak c with
  | none => exact Or.inl rfl
  | some o => exact Or.inr ⟨o, rfl, touchStep_old_fits hI h hne ho, touchStep_noTie hI h hne ho⟩

theorem foldOK_of_W {E : BEnv M} {U : List Bell} {cur : Bell} {new : M Bell (List Sock)} :
    ∀ (l : List Bell) (ch : List Bell) (st : BSt M), NInv E st → FoldW E U cur new l (ch, st) →
      FoldOK E U cur new l (ch, st)
  | [], _, _, _, _ => trivial
  | c :: l, ch, st, hI, ⟨h1, h2⟩ =>
    ⟨touchOK_of_W hI h1, fun ⟨ch', st'⟩ h => foldOK_of_W l ch' st' (touchStep_nInv hI h) (h2 _ h)⟩

theorem touchFold_nInv {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)} :
    ∀ (l : List Bell) (ch ch' : List Bell) (st st' : BSt M), NInv E st →
      l.foldl (touchStep E cur new) (some (ch, st)) = some (ch', st') → NInv E st'
  | [], _, _, _, _, hI, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hI
  | c :: l, ch, ch', st, st', hI, h => by
    simp only [List.foldl_cons] at h
    cases h1 : touchStep E cur new (some (ch, st)) c with
    | none => rw [h1, touchFold_none] at h; cases h
    | some p =>
      obtain ⟨chm, stm⟩ := p
      rw [h1] at h
      exact touchFold_nInv l chm ch' stm st' (touchStep_nInv hI h1) h

/-- **A step of the fixed worklist keeps `NInv`.** -/
theorem bakeStep_nInv {E : BEnv M} {cur : Bell} {rest q' : List Bell} {qs qs' : M Bell Unit} {st st' : BSt M}
    (hI : NInv E st) (h : bakeStep E cur rest qs st = some (q', qs', st')) : NInv E st' := by
  simp only [bakeStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨sites, _, new, _, ⟨changed, st3⟩, hfold, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, rfl⟩ := he
  have hI' : NInv E ({ st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) } : BSt M) :=
    ⟨hI.fix, hI.bak, hI.ok⟩
  exact touchFold_nInv _ [] changed _ st3 hI' hfold

/-- **A step lowers the measure** when its fold is `FoldW` (no tie clause),
from a state of `NInv`. -/
theorem bakeStep_drop_of_W {E : BEnv M} {U : List Bell} {cur : Bell} {rest q' : List Bell} {qs qs' : M Bell Unit}
    {st st' : BSt M} (hI : NInv E st) (h : bakeStep E cur rest qs st = some (q', qs', st'))
    (hw : StepFold (FoldW E U cur) E cur st) :
    LexLt (bakeMeasure U q' st') (bakeMeasure U (cur :: rest) st) :=
  bakeStep_drop h fun sites new hs hn =>
    have hI' : NInv E ({ st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) } : BSt M) :=
      ⟨hI.fix, hI.bak, hI.ok⟩
    foldOK_of_W _ [] _ hI' (hw sites new hs hn)

/-- **What is left of `BakeEnds`, as a measure, at one environment**: a
finite list `U` and a set `Rs` of states that holds of the first one, such
that every step from a state of `Rs` (and of `NInv`, which is proved) returns
into `Rs` (b), and every callee whose bake changes is in `U` (c; that its
old bake has a noun is proved, `touchStep_old_fits`). -/
def BakeDropsAt (E : BEnv M) : Prop :=
  ∃ (U : List Bell) (Rs : List Bell → M Bell Unit → BSt M → Prop),
    Rs [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) ∧
    ∀ cur rest qs st, Rs (cur :: rest) qs st → NInv E st → ∃ q' qs' st',
      bakeStep E cur rest qs st = some (q', qs', st') ∧ Rs q' qs' st' ∧
      StepFold (FoldW E U cur) E cur st

/-- **The worklist ends, with no tie hypothesis.** -/
theorem bakeLoop_halts_of_dropsAt {E : BEnv M} (h : BakeDropsAt E) :
    ∃ n st, bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st := by
  obtain ⟨U, Rs, h0, hs⟩ := h
  refine bakeLoop_halts E U (fun q qs st => Rs q qs st ∧ NInv E st) ⟨h0, nInv_init E⟩ ?_
  intro cur rest qs st ⟨hR, hI⟩
  obtain ⟨q', qs', st', h1, hR', hw⟩ := hs cur rest qs st hR hI
  exact ⟨q', qs', st', h1, ⟨hR', bakeStep_nInv hI h1⟩, bakeStep_drop_of_W hI h1 hw⟩

end Bake

namespace PokeM

variable {M : Type → Type → Type} [Treap M] {J H R : Type}

/-- **What is left of `BakeEnds`, as a measure**: `BakeDropsAt` at the
environment of every poke from an `InvB` state. -/
def BakeDrops (lib : Lib) (env : Env R) (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (fuel : Noun → Noun → LongB M → J → Nat) (regOf : J → R) : Prop :=
  ∀ s f (L : LongB M) j hot pr dats memo' rd reg', InvB lib L →
    skaPoke env (fuel s f L j) (Sock.mk Cape.yes s, f) L.memo (regOf j) = some (pr, dats, memo', rd, reg') →
    BakeDropsAt (anaEnv jet fold frozen s f L j hot dats memo' rd reg')

/-- **`BakeHalts` from the measure.** -/
theorem bakeHalts_of_drops {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → J → Nat} {regOf : J → R}
    (h : BakeDrops lib env jet fold frozen fuel regOf) : BakeHalts lib env jet fold frozen fuel regOf :=
  fun s f L j hot pr dats memo' rd reg' hI hp => bakeLoop_halts_of_dropsAt (h s f L j hot pr dats memo' rd reg' hI hp)

/-- **The leaf H2 of `HaltLeaves13`** at the fuel `bakeFuel`, from the
measure, with no tie hypothesis. -/
theorem bakeEnds_of_drops {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → J → Nat} {regOf : J → R}
    (h : BakeDrops lib env jet fold frozen fuel regOf) : BakeEnds lib env jet fold frozen fuel bakeFuel regOf :=
  bakeEnds_of_halts (bakeHalts_of_drops h)

end PokeM

end SkaModel
end Formalization
