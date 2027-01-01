import proofs.Total.ColShape

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+bake-need`, `+sure-of`, and the record `res` of `member`

* `bakeGo_some`: `+bake-need` (Hoon `++  bake-need`, model `bakeNeed`) returns on a need with no `%lax`, at every
  sock, and the need handed back has no `%lax`.  Its crash sites: `+need-fits` at a `%lax` whose noun has a cell
  for a head, the trap `all` at a `%lax`, the case `%lax` of the loop where the test says no, and
  `data:(known-sock j)` at `%void` in `all`.  The last is not reached: `all` runs only inside a part that the sock
  knows wholly and whose noun fits the need, and the head and the tail of such a sock are such socks.
* `sureOfS_ret`: `+sure-of` returns under (LOOK0).
* `memberRes_ret`: the run of `member` up to its record `res` returns (the run of the body, `+collapse-shape`,
  `+bake-need`, `+sure-of`), under the three static hypotheses of `runBody_ret_inst`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## `+need-fits` -/

theorem needFits_some : ∀ (n : Need) (d : Noun), noLax n = true → ∃ b, needFits n d = some b
  | Need.none, _, _ => ⟨true, rfl⟩
  | Need.this _, _, _ => ⟨true, rfl⟩
  | Need.lax _ _ _ _, _, h => by simp [noLax] at h
  | Need.pair _ _, Noun.atom _, _ => ⟨false, rfl⟩
  | Need.pair p q, Noun.cell a b, h => by
    simp only [noLax, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := needFits_some p a h.1
    obtain ⟨y, hy⟩ := needFits_some q b h.2
    cases x
    · exact ⟨false, by simp [needFits, hx]⟩
    · exact ⟨y, by simp [needFits, hx, hy]⟩
  | Need.both _ _ _, Noun.atom _, _ => ⟨false, rfl⟩
  | Need.both _ p q, Noun.cell a b, h => by
    simp only [noLax, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := needFits_some p a h.1
    obtain ⟨y, hy⟩ := needFits_some q b h.2
    cases x
    · exact ⟨false, by simp [needFits, hx]⟩
    · exact ⟨y, by simp [needFits, hx, hy]⟩

theorem fits_bind {x y : Option Bool} (h : (x.bind fun b => if b then y else some false) = some true) :
    x = some true ∧ y = some true := by
  cases x with
  | none => simp at h
  | some b =>
    cases b
    · simp at h
    · exact ⟨rfl, by simpa using h⟩

/-! ## The head and the tail of a sock that is wholly known -/

theorem hed_all {c : Cape} (a b : Noun) (h : Ca.all c = true) :
    ∃ c', So.hed (Sock.mk c (Noun.cell a b)) = Sock.mk c' a ∧ Ca.all c' = true := by
  cases c with
  | yes => exact ⟨Cape.yes, rfl, rfl⟩
  | no => simp [Ca.all] at h
  | cell ch ct =>
    simp only [Ca.all, Bool.and_eq_true] at h
    exact ⟨ch, rfl, h.1⟩

theorem tel_all {c : Cape} (a b : Noun) (h : Ca.all c = true) :
    ∃ c', So.tel (Sock.mk c (Noun.cell a b)) = Sock.mk c' b ∧ Ca.all c' = true := by
  cases c with
  | yes => exact ⟨Cape.yes, rfl, rfl⟩
  | no => simp [Ca.all] at h
  | cell ch ct =>
    simp only [Ca.all, Bool.and_eq_true] at h
    exact ⟨ct, rfl, h.2⟩

/-! ## `+bake-need` -/

/-- The trap `all` returns inside a part that the sock knows wholly and whose noun fits the need. -/
theorem bakeAll_some : ∀ (n : Need) (c : Cape) (d : Noun) (imm : List (Nat × Noun)), noLax n = true →
    Ca.all c = true → needFits n d = some true → ∃ i, bakeAll n (Sock.mk c d) imm = some i
  | Need.none, _, _, imm, _, _, _ => ⟨imm, rfl⟩
  | Need.this r, _, d, imm, _, _, _ => ⟨(r, d) :: imm, rfl⟩
  | Need.lax _ _ _ _, _, _, _, h, _, _ => by simp [noLax] at h
  | Need.pair _ _, _, Noun.atom _, _, _, _, hf => by simp [needFits] at hf
  | Need.pair p q, c, Noun.cell a b, imm, hl, hc, hf => by
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [needFits] at hf
    obtain ⟨fp, fq⟩ := fits_bind hf
    obtain ⟨c1, e1, a1⟩ := hed_all a b hc
    obtain ⟨c2, e2, a2⟩ := tel_all a b hc
    obtain ⟨i, hi⟩ := bakeAll_some p c1 a imm hl.1 a1 fp
    obtain ⟨j, hj⟩ := bakeAll_some q c2 b i hl.2 a2 fq
    exact ⟨j, by simp only [bakeAll, e1, e2, hi, Option.bind_some, hj]⟩
  | Need.both _ _ _, _, Noun.atom _, _, _, _, hf => by simp [needFits] at hf
  | Need.both r p q, c, Noun.cell a b, imm, hl, hc, hf => by
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [needFits] at hf
    obtain ⟨fp, fq⟩ := fits_bind hf
    obtain ⟨c1, e1, a1⟩ := hed_all a b hc
    obtain ⟨c2, e2, a2⟩ := tel_all a b hc
    obtain ⟨i, hi⟩ := bakeAll_some p c1 a ((r, Noun.cell a b) :: imm) hl.1 a1 fp
    obtain ⟨j, hj⟩ := bakeAll_some q c2 b i hl.2 a2 fq
    exact ⟨j, by simp only [bakeAll, knownData, e1, e2, hi, Option.bind_some, hj]⟩

/-- The test of a node returns on a need with no `%lax`; where it says yes the sock is wholly known and fits. -/
theorem bakeTest_some {n : Need} (hl : noLax n = true) (k : Sock) :
    ∃ b, bakeTest (needFits n) k = some b ∧
      (b = true → ∃ c d, k = Sock.mk c d ∧ Ca.all c = true ∧ needFits n d = some true) := by
  cases k with
  | void => exact ⟨false, rfl, fun h => by cases h⟩
  | mk c d =>
    simp only [bakeTest]
    by_cases hc : Ca.all c = true
    · rw [ite_eq_left hc]
      obtain ⟨b, hb⟩ := needFits_some n d hl
      exact ⟨b, hb, fun e => ⟨c, d, rfl, hc, e ▸ hb⟩⟩
    · rw [ite_eq_right hc]
      exact ⟨false, rfl, fun h => by cases h⟩

theorem noLax_cons_of {a b : Need} (ha : noLax a = true) (hb : noLax b = true) : noLax (consNeed a b) = true := by
  rw [noLax_consNeed, ha, hb]; rfl

/-- **The loop of `+bake-need` returns** on a need with no `%lax`, with a need with no `%lax`. -/
theorem bakeGo_some : ∀ (n : Need) (k : Sock) (imm : List (Nat × Noun)), noLax n = true →
    ∃ r, bakeGo n k imm = some r ∧ noLax r.1 = true
  | Need.none, k, imm, hl => by
    obtain ⟨b, hb, hfit⟩ := bakeTest_some hl k
    cases b
    · exact ⟨(Need.none, imm), by simp [bakeGo, hb], rfl⟩
    · obtain ⟨c, d, rfl, hc, hf⟩ := hfit rfl
      obtain ⟨i, hi⟩ := bakeAll_some _ c d imm hl hc hf
      exact ⟨(Need.none, i), by simp [bakeGo, hb, hi], rfl⟩
  | Need.this r, k, imm, hl => by
    obtain ⟨b, hb, hfit⟩ := bakeTest_some hl k
    cases b
    · exact ⟨(Need.this r, imm), by simp [bakeGo, hb], rfl⟩
    · obtain ⟨c, d, rfl, hc, hf⟩ := hfit rfl
      obtain ⟨i, hi⟩ := bakeAll_some _ c d imm hl hc hf
      exact ⟨(Need.none, i), by simp [bakeGo, hb, hi], rfl⟩
  | Need.lax _ _ _ _, _, _, hl => by simp [noLax] at hl
  | Need.pair p q, k, imm, hl => by
    obtain ⟨b, hb, hfit⟩ := bakeTest_some hl k
    cases b
    · simp only [noLax, Bool.and_eq_true] at hl
      obtain ⟨l, hl', nl⟩ := bakeGo_some p (So.hed k) imm hl.1
      obtain ⟨r, hr, nr⟩ := bakeGo_some q (So.tel k) l.2 hl.2
      exact ⟨(consNeed l.1 r.1, r.2), by simp [bakeGo, hb, hl', hr], noLax_cons_of nl nr⟩
    · obtain ⟨c, d, rfl, hc, hf⟩ := hfit rfl
      obtain ⟨i, hi⟩ := bakeAll_some _ c d imm hl hc hf
      exact ⟨(Need.none, i), by simp [bakeGo, hb, hi], rfl⟩
  | Need.both x p q, k, imm, hl => by
    obtain ⟨b, hb, hfit⟩ := bakeTest_some hl k
    cases b
    · simp only [noLax, Bool.and_eq_true] at hl
      obtain ⟨l, hl', nl⟩ := bakeGo_some p (So.hed k) imm hl.1
      obtain ⟨r, hr, nr⟩ := bakeGo_some q (So.tel k) l.2 hl.2
      have hc := noLax_cons_of nl nr
      refine ⟨_, by simp only [bakeGo, hb, Option.bind_some, Bool.false_eq_true, ite_false, hl', hr,
        Option.map_some]; rfl, ?_⟩
      split
      · rename_i u v e
        rw [e] at hc
        simpa [noLax] using hc
      · rfl
    · obtain ⟨c, d, rfl, hc, hf⟩ := hfit rfl
      obtain ⟨i, hi⟩ := bakeAll_some _ c d imm hl hc hf
      exact ⟨(Need.none, i), by simp [bakeGo, hb, hi], rfl⟩

theorem noLax_of_allocB : ∀ n : Need, AllocB (needToOrd n) → noLax n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair p q, h => by
    simp only [needToOrd, AllocB] at h
    simp [noLax, noLax_of_allocB p h.2.1, noLax_of_allocB q h.2.2]
  | Need.both _ p q, h => by
    simp only [needToOrd, AllocB] at h
    simp [noLax, noLax_of_allocB p h.2.1, noLax_of_allocB q h.2.2]
  | Need.lax _ _ _ _, h => by simp only [needToOrd, AllocB] at h

/-- **`+bake-need` returns** on a need whose shape allocates (the need of `+collapse-shape`). -/
theorem bakeNeed_ret {n : Need} (h : AllocB (needToOrd n)) (know : Sock) :
    ∃ bak, bakeNeed n know = some bak ∧ noLax bak.1 = true :=
  bakeGo_some n know [] (noLax_of_allocB n h)

/-! ## `+sure-of` -/

/-- **`+sure-of` returns** under (LOOK0). -/
theorem sureOfS_ret {S : Type} [HoonSet S] (ned : NeedOrd) (lok : S) (less : Cape) (hn : NormO ned)
    (hl : 0 ∉ HoonSet.toList lok) : ∃ o, sureOfS ned lok less = some o := by
  obtain ⟨t, ht, -⟩ := i12_ok less (I1.mk ned lok []) (by rw [allN, allNF]; exact ⟨hn, hl, trivial⟩)
  exact ⟨_, by unfold sureOfS; rw [ht]; rfl⟩

/-! ## The record `res` of `member` -/

/-- (NORM) and (LOOK0) of a lazy need of the bundle, as `+shape-collapse` reads them. -/
theorem GoalOK.colPre {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) :
    NormO (needToOrd laz.sure.ned) ∧ 0 ∉ HoonSet.toList laz.sure.lok ∧
    ∀ e ∈ laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok :=
  ⟨normO_of_noPNN h.tidy.norm.1, h.look, fun e he => ⟨normO_of_noPNN (h.tidy.norm.2 e he), (h.ents.1 e he).look⟩⟩

/-- **The run of `member` up to its record `res` returns**: the run of the body toward `%done`, `+collapse-shape`,
`+bake-need` and `+sure-of`, at every sock of the bell that is not `%void`.  (DONE-FIT) is the last argument; its
default `done_fit` (`RetBody.lean`) takes it from the context, or from the run, the record or the result of `member`
that the caller has in hand. -/
theorem memberRes_ret {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (cape : Cape) (dat : Noun) (hel fre : Cape)
    (hdf : DoneFit env.mine nm := by done_fit) :
    ∃ nex s1 nedF g2 bak sur,
      runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done nex s1 ∧
      collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2) ∧ OnlyRe s1.g g2 ∧
      (flattenNeed nedF).Nodup ∧ (∀ x ∈ flattenNeed nedF, s1.g.re ≤ x ∧ x < g2.re) ∧ NoPNN nedF ∧
      AllocB (needToOrd nedF) ∧
      bakeNeed nedF (Sock.mk cape dat) = some bak ∧ noLax bak.1 = true ∧
      memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre =
        some (⟨needToOrd bak.1, nex.laz, nedF, bak, nex.th.there, sur⟩, { s1 with g := g2 }) := by
  obtain ⟨nex, s1, hrun, P⟩ := runBody_ret_inst he hh hc hx hdf
  obtain ⟨hn, hl, hents⟩ := P.need.colPre
  obtain ⟨nedF, g2, hcol, o, nd, rg, pn, ab⟩ := collapseShapeS_ret ⟨cape, hel⟩ fre s1.g P.th.args hn hl hents
  obtain ⟨bak, hbak, nb⟩ := bakeNeed_ret ab (Sock.mk cape dat)
  obtain ⟨sur, hsur⟩ := sureOfS_ret (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape hn hl
  refine ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, o, nd, rg, pn, ab, hbak, nb, ?_⟩
  simp only [memberRes, hrun, Option.bind_some, hcol, hbak, hsur, Option.map_some]

end Formalization.SkaModel.Total
