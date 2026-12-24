import lemmas.Total.NaryWire
import lemmas.Total.FinishWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The number of arguments of a straight against its need (track OPT, run one)

The two fields `one` and `fit` of `QRetO.CacheOpt` (`OptStepInst.lean`) compare the number of arguments of an entry of
the two caches with what the split of a subject by its need gives.  Both come from ONE fact of a straight, that
`+count-args` of its need is its number of arguments:

    NeedCount c  :=  countArgs c.need = some c.nargs

* `split_count`: `split need s = some args` gives `countArgs need = some args.length` (the split has one value per
  leaf that `+count-args` counts);
* `fit_of_count`: **the field `fit`** of a straight with `NeedCount`, as an equality;
* `toStraightF_count`: **`+to-straight` gives `NeedCount`**, by its definition (its `n-args` IS `+count-args` of the
  need it hands out), on any block graph and any need, with no hypothesis;
* `finPes_count`, `memberDone_count`: so does the end of `finish`, hence `member` of `+compile-scc-in` at `%done`,
  with no hypothesis on the statics of the compile;
* `memberQ_count`: the totality track's `MemberQ` at `NeedCount` (its chain `NaryWire` from `MemberQ Q` to
  `naryQ_sccArm` / `naryQ_unaryArm` then gives `NeedCount` of every straight a compile writes to `nary.cache`);
* `one_of_this`: **the field `one`** of a straight whose need is one register.

NOT here: `NeedCount` of the entries of `nary.cache` at a state with the invariant, and `need = NeedOrd.this` of
the entries of `mono.cache`.  The invariant of the instance (`InvXN.nary`, `InvXO.mono`) speaks of `OptOK` alone,
which says nothing of the need; a clause there is the totality track's to add.  This file imports only the two
files of the totality track it reads (`NaryWire`, `FinishWire`), so that `DireRet.lean` can import it: the three
calls `naryQ_sccArm (memberQ_opt hN) ..` / `naryQ_unaryArm (memberQ_opt hN) ..` of `stepKeepsN` have a twin at
`memberQ_count`, with no premise.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`+count-args` of the need of a straight is its number of arguments.** -/
def NeedCount (c : Straight TM) : Prop := countArgs c.need = some c.nargs

/-- **The split of a subject by a need has one value per leaf that `+count-args` counts.** -/
theorem split_count : ∀ (n : NeedOrd) (s : Noun) (args : List Noun), split n s = some args →
    countArgs n = some args.length
  | NeedOrd.none, _, args, h => by
    simp only [split, Option.some.injEq] at h
    subst h
    rfl
  | NeedOrd.this, s, args, h => by
    simp only [split, Option.some.injEq] at h
    subst h
    rfl
  | NeedOrd.pair p q, Noun.cell a b, args, h => by
    simp only [split] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [countArgs, split_count p a x hx, split_count q b y hy]
  | NeedOrd.both p q, Noun.cell a b, args, h => by
    simp only [split] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [countArgs, split_count p a x hx, split_count q b y hy]
  | NeedOrd.pair _ _, Noun.atom _, _, h => by simp [split] at h
  | NeedOrd.both _ _, Noun.atom _, _, h => by simp [split] at h
  | NeedOrd.lax _ _, _, _, h => by simp [split] at h

/-- **The field `fit` of `CacheOpt`, of a straight with `NeedCount`**: the split of a subject by its need gives
exactly its number of arguments. -/
theorem fit_of_count {c : Straight TM} (h : NeedCount c) {s : Noun} {args : List Noun}
    (hs : split c.need s = some args) : c.nargs = args.length := by
  have e := split_count c.need s args hs
  unfold NeedCount at h
  rw [h] at e
  exact Option.some.inj e

/-- **The field `one` of `CacheOpt`, of a straight with `NeedCount` whose need is one register.** -/
theorem one_of_this {c : Straight TM} (h : NeedCount c) (hn : c.need = NeedOrd.this) : c.nargs = 1 := by
  unfold NeedCount at h
  rw [hn] at h
  exact (Option.some.inj h).symm

/-- **`+to-straight` gives `NeedCount`**: its `n-args` is `+count-args` of the need it hands out. -/
theorem toStraightF_count {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks ned o = some str) : NeedCount str := by
  unfold toStraightF at h
  obtain ⟨start, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨input, st1⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nargs, hcnt, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hcnt
  · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hcnt

/-- The end of `finish` gives `NeedCount`, at `~` and at a pessimized need. -/
theorem finPes_count {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)} {ned : Need} {o : Nat}
    {g : Comp.Gen TM} {str : Straight TM} (h : finPes ring pes ned o g = some str) : NeedCount str := by
  unfold finPes at h
  cases pes with
  | none => exact toStraightF_count h
  | some x =>
    obtain ⟨b, np⟩ := x
    obtain ⟨⟨⟨nd, first⟩, g'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact toStraightF_count h

/-- **`member` of `+compile-scc-in` at `%done` gives a straight with `NeedCount`**, with no hypothesis. -/
theorem memberDone_count {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm keep was prev topB = some out) : NeedCount out.str := by
  cases hbl : b.less with
  | void =>
    unfold memberDone at h
    rw [hbl] at h
    cases h
  | mk cape dat =>
    cases hres : memberRes env snd nm (Sock.mk cape dat) with
    | none =>
      unfold memberDone at h
      rw [hbl] at h
      simp only [hres, Option.bind_none] at h
      cases h
    | some p =>
      obtain ⟨r, st⟩ := p
      obtain ⟨pes, hfin, -⟩ := memberDone_str hbl hres h
      obtain ⟨s3, g3, g4, -, -, -, h5⟩ := finishS_parts hfin
      exact finPes_count h5

/-- **The totality track's `MemberQ` at `NeedCount`.** -/
theorem memberQ_count : MemberQ (fun _ s => NeedCount s) :=
  fun env code b nm keep was prev out _ _ _ _ _ _ _ h => memberDone_count h

end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.split_count
#print axioms Formalization.SkaModel.Opt.fit_of_count
#print axioms Formalization.SkaModel.Opt.toStraightF_count
#print axioms Formalization.SkaModel.Opt.memberDone_count
#print axioms Formalization.SkaModel.Opt.memberQ_count
#check @Formalization.SkaModel.Opt.fit_of_count
#check @Formalization.SkaModel.Opt.memberQ_count
