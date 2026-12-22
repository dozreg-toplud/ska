import lemmas.Fin.FinShapeFork

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The arm `+laze-lerf` against `+lerf` (track FIN, run twelve): the law up to its two clauses on blocks

`+lerf` (the model `lerfS`) reads of the lazy need two things: what its blocks may want of the noun
(`+lazy-want`), and whether every soft label is met from the need by moves alone (the `levy` of
`+lazy-soft-ok`).  `+laze-lerf` reads the same of the `laze`: `+laze-want` and `+laze-soft-ok`.

`lerf_rel`: where the goal of `+run-shape` is related by blocks to the goal of `+run`, and the two readings
agree (premises `hW`, `hK`), `+laze-lerf` answers what `+lerf` answers: `~` against `~`, a need against a need,
and the two needs are related by blocks (neither has an entry).

The two premises are NOT consequences of the relation by blocks as `FinShapeBlocks.lean` states it: a soft entry
of the `laze` stands against a block of soft labels whose needs are pieces pairwise apart, but `+look-ord` adds
the looks to each piece, and the looked pieces are not apart (row E12: a block of the pieces `(none, {6})` and
`(none, {30, 6})`).  They are executed at every related point of the paired walks (rows E10 and E12 of the
report, section 65).  What the relation needs as one more clause of a soft block is written there.

`softOkP` is the `levy` of `+lazy-soft-ok` as a function of `sofp.gen` (`softOk_run`: where the levy of the
model returns, it returns this, and the state is as it was).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- The `levy` of `+lazy-soft-ok` as a function of `sofp.gen`. -/
def softOkP (sofp : TM SoftPart) (lo : NeedOrd) : List (LazyEnt LS) → Option Bool
  | [] => some true
  | e :: rest => match HoonMap.get sofp e.o with
    | Option.none => softOkP sofp lo rest
    | some _ => (lookOrd (needToOrd e.sure.ned) e.sure.lok).bind fun w =>
        if movable lo w then softOkP sofp lo rest else some false

theorem pureS_inv {α : Type} {a b : α} {s s' : GenSf TM} (h : (pure a : CMS TM α) s = some (b, s')) :
    a = b ∧ s = s' := by
  have h' : some (a, s) = some (b, s') := h
  cases h'
  exact ⟨rfl, rfl⟩

theorem softOkEnt_run {lo : NeedOrd} {e : LazyEnt LS} {st st' : GenSf TM} {b : Bool}
    (h0 : softOkEnt lo e st = some (b, st')) :
    st' = st ∧ ((HoonMap.get st.sofp e.o = Option.none ∧ b = true) ∨
      ∃ p w, HoonMap.get st.sofp e.o = some p ∧ lookOrd (needToOrd e.sure.ned) e.sure.lok = some w ∧
        b = movable lo w) := by
  unfold softOkEnt at h0
  obtain ⟨sof, s1, e1, h1⟩ := bind_some h0
  clear h0
  have e1' : some (HoonMap.get st.sofp e.o, st) = some (sof, s1) := e1
  cases e1'
  clear e1
  cases hs : HoonMap.get st.sofp e.o with
  | none =>
    rw [hs] at h1
    obtain ⟨rfl, rfl⟩ := pureS_inv h1
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some p =>
    rw [hs] at h1
    dsimp only at h1
    obtain ⟨p', s2, e2, h2⟩ := bind_some h1
    clear h1
    have hs2 : s2 = st := by
      unfold softSaneGot at e2
      rw [hs] at e2
      simp only [Option.bind_some] at e2
      split at e2
      · cases e2; rfl
      · cases e2
    clear e2
    subst hs2
    cases hw : lookOrd (needToOrd e.sure.ned) e.sure.lok with
    | none => rw [hw] at h2; cases h2
    | some w =>
      rw [hw] at h2
      obtain ⟨rfl, rfl⟩ := pureS_inv h2
      exact ⟨rfl, Or.inr ⟨p, w, rfl, rfl, rfl⟩⟩

/-- Where the `levy` of `+lazy-soft-ok` returns, it returns `softOkP` of `sofp.gen`, and the state is as it
was. -/
theorem softOk_run {lo : NeedOrd} : ∀ (ents : List (LazyEnt LS)) {st st' : GenSf TM} {ok : Bool},
    lazySoftOk lo ents st = some (ok, st') → st' = st ∧ softOkP st.sofp lo ents = some ok
  | [], st, st', ok, h => by
    obtain ⟨rfl, rfl⟩ := pureS_inv h
    exact ⟨rfl, rfl⟩
  | e :: rest, st, st', ok, h => by
    simp only [lazySoftOk] at h
    obtain ⟨b, s1, e1, h⟩ := bind_some h
    obtain ⟨rfl, hb⟩ := softOkEnt_run e1
    cases b with
    | false =>
      obtain ⟨rfl, rfl⟩ := pureS_inv h
      refine ⟨rfl, ?_⟩
      rcases hb with ⟨_, hb⟩ | ⟨p, w, hp, hw, hb⟩
      · cases hb
      · simp only [softOkP, hp, hw, Option.bind_some, ← hb]
        rfl
    | true =>
      obtain ⟨rfl, ih⟩ := softOk_run rest h
      refine ⟨rfl, ?_⟩
      rcases hb with ⟨hp, _⟩ | ⟨p, w, hp, hw, hb⟩
      · simp only [softOkP, hp]
        exact ih
      · simp only [softOkP, hp, hw, Option.bind_some, ← hb]
        exact ih

/-- `+need-ord-alloc-regs` gives a need of the shape, and makes no block. -/
theorem allocRegs_ord : ∀ (n : NeedOrd) {g g' : Gen TM} {nd : Need}, needOrdAllocRegs n g = some (nd, g') →
    needToOrd nd = n ∧ g'.bo = g.bo
  | NeedOrd.none, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨rfl, rfl⟩ := pureC_inv h
    exact ⟨rfl, rfl⟩
  | NeedOrd.this, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨r, g1, e1, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_inv h
    exact ⟨rfl, re_inv e1⟩
  | NeedOrd.pair p q, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨a1, a2⟩ := allocRegs_ord p e1
    obtain ⟨b1, b2⟩ := allocRegs_ord q e2
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_inv h
      exact ⟨by simp only [needToOrd, a1, b1], by rw [b2, a2]⟩
  | NeedOrd.both p q, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨r, g0, e0, h⟩ := bindC_some h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨a1, a2⟩ := allocRegs_ord p e1
    obtain ⟨b1, b2⟩ := allocRegs_ord q e2
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_inv h
      exact ⟨by simp only [needToOrd, a1, b1], by rw [b2, a2, re_inv e0]⟩
  | NeedOrd.lax p q, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨k, g00, e00, h⟩ := bindC_some h
    obtain ⟨r, g0, e0, h⟩ := bindC_some h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨a1, a2⟩ := allocRegs_ord p e1
    obtain ⟨b1, b2⟩ := allocRegs_ord q e2
    obtain ⟨rfl, rfl⟩ := pureC_inv h
    exact ⟨by simp only [needToOrd, a1, b1], by rw [b2, a2, re_inv e0, re_inv e00]⟩

/-- **The arm `+laze-lerf` against `+lerf`**, up to the two readings of the blocks.  `hW`: `+laze-want` of the
entries is `+lazy-want` of the entries.  `hK`: the `levy` of `+laze-soft-ok` is the `levy` of `+lazy-soft-ok`,
for every need to meet from. -/
theorem lerf_rel {sofs : LS} {ρ : Rens} {l : Laze LS} {nex : NextL LS} {q r : Nomm} {st st' : GenSf TM}
    {res : Option (NextL LS)} (hR : RelB sofs st.sofp ρ l nex.laz) (hN : NormO l.sure.ned)
    (hW : lazeWant (⟨SureO.bunt, l.ents⟩ : Laze LS) = lazyWant (⟨Sure.bunt, nex.laz.ents⟩ : Lazy LS))
    (hK : ∀ lo, lazeSoftOk sofs lo l.ents = softOkP st.sofp lo nex.laz.ents)
    (hrun : lerfS nex q r st = some (res, st')) :
    ∃ res', lazeLerf sofs l q r = some res' ∧
      ((res = Option.none ∧ res' = Option.none ∧ st' = st) ∨
       ∃ nx l', res = some nx ∧ res' = some l' ∧ RelB sofs st'.sofp ρ l' nx.laz ∧ l'.ents = [] ∧
         nx.laz.ents = []) := by
  unfold lerfS at hrun
  obtain ⟨lo, s1, e1, h1⟩ := bind_some hrun
  clear hrun
  obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
  clear e1
  have f1' : ((lazyWant (⟨Sure.bunt, nex.laz.ents⟩ : Lazy LS)).bind fun w => (layOf q Lay.p).bind fun a =>
      (layOf r Lay.p).map fun b => laxOrd w a b).map (fun a => (a, st.g)) = some (lo, g1) := f1
  clear f1
  obtain ⟨lo', f2, hc⟩ := Option.map_eq_some_iff.1 f1'
  clear f1'
  cases hc
  cases hw : lazyWant (⟨Sure.bunt, nex.laz.ents⟩ : Lazy LS) with
  | none => rw [hw] at f2; cases f2
  | some w =>
  rw [hw] at f2
  cases ha : layOf q Lay.p with
  | none => rw [ha] at f2; cases f2
  | some a =>
  rw [ha] at f2
  cases hb : layOf r Lay.p with
  | none => rw [hb] at f2; cases f2
  | some b =>
  rw [hb] at f2
  have hlo : lo = laxOrd w a b := by
    have : some (laxOrd w a b) = some lo := f2
    cases this
    rfl
  clear f2
  subst hlo
  obtain ⟨ok, s2, e2, h2⟩ := bind_some h1
  clear h1
  have hst1 : ({ st with g := st.g } : GenSf TM) = st := by cases st; rfl
  rw [hst1] at e2
  obtain ⟨hs2, hok⟩ := softOk_run _ e2
  clear e2
  subst hs2
  have hsh : lazeLerf sofs l q r = some (if (!ok) = true then Option.none
      else some ⟨⟨uniOrd l.sure.ned (laxOrd w a b), l.sure.lok⟩, []⟩) := by
    simp only [lazeLerf, hW, hw, ha, hb, Option.bind_some, hK, hok, Option.map_some]
  cases ok with
  | false =>
    obtain ⟨hr, hs⟩ := pureS_inv h2
    exact ⟨_, hsh, Or.inl ⟨hr.symm, rfl, hs.symm⟩⟩
  | true =>
    dsimp only [Bool.not_true] at h2
    rw [if_neg (by simp)] at h2
    obtain ⟨l1, s3, e3, h3⟩ := bind_some h2
    clear h2
    obtain ⟨g3, f3, hs3⟩ := liftS_inv e3
    obtain ⟨o, s4, e4, h4⟩ := bind_some h3
    obtain ⟨s, s5, e5, h5⟩ := bind_some h4
    obtain ⟨sX, h6⟩ : ∃ sX : GenSf TM,
        (liftS (copyNeed nex.laz.sure.ned l1 []) >>= fun x => liftS (addOps o x.2) >>= fun _ =>
          (pure (some (⟨⟨⟨x.1, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS)) : CMS TM (Option (NextL LS)))) sX =
          some (res, st') := by
      by_cases hd : s.g.drop = true
      · rw [if_pos hd] at h5
        exact ⟨_, h5⟩
      · rw [if_neg hd] at h5
        obtain ⟨u, s6, e6, h6⟩ := bind_some h5
        exact ⟨_, h6⟩
    obtain ⟨⟨ned, ops⟩, s7, e7, h7⟩ := bind_some h6
    obtain ⟨g7, f7, hs7⟩ := liftS_inv e7
    obtain ⟨u2, s8, e8, h8⟩ := bind_some h7
    obtain ⟨hr, hs⟩ := pureS_inv h8
    have hl1 := (allocRegs_ord _ f3).1
    have hnl : NormO (needToOrd l1) := by
      rw [hl1]
      exact normO_of_allocO _ (laxOrd_alloc _ w a b (Nat.le_refl _))
    have hned := (copyNeed_ord f7 (by rw [← hR.ned]; exact hN) hnl).1
    refine ⟨_, hsh, Or.inr ⟨_, _, hr.symm, rfl, ⟨?_, hR.lok, BlkE.nil⟩, rfl, rfl⟩⟩
    show uniOrd l.sure.ned (laxOrd w a b) = needToOrd ned
    rw [hned, hl1, hR.ned]

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.softOk_run
#print axioms Formalization.SkaModel.RunSpec.Drv.allocRegs_ord
#print axioms Formalization.SkaModel.RunSpec.Drv.lerf_rel
