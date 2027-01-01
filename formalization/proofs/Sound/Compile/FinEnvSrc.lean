import proofs.Sound.Compile.FinEnvInv
import proofs.Sound.Compile.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Every entry of the table the driver builds is a logged compile

The two steps by a member: a sweep (`%may`, `%must`) writes `sure.cache` only (`sweepMember_nary`), and a straight that
the final pass writes at `%done` is `memberDone` in the environment of a compile that the run logged
(`doneMember_src`). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- **The compile behind a straight**: `e` is a compile of `b` in the final pass, and `s` is the straight of
`memberDone` of `T.inl b` in the environment of `e`, with what `member` read of `sure.cache` and `map-local`. -/
abbrev SrcAt (T : Tab) (e : Ev) (b : Bell) (s : Straight TM) : Prop :=
  e.kind = Kind.done ∧ e.b = b ∧ ∃ nm out, T.inl b = some nm ∧
    memberDone (e.env T) (sndOf T.code) b nm (T.held b).1 (T.held b).2 e.keep (get e.c.sure b) (get e.ml b) NeedOrd.none = some out ∧
    out.str = s

/-- Every straight of a table has its compile in the log. -/
abbrev NarySrc (T : Tab) (m : Tbl (Straight TM)) (log : List Ev) : Prop :=
  ∀ b s, get m b = some s → ∃ e ∈ log, SrcAt T e b s

theorem sweepMember_nary {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml', c')) : c'.nary = c.nary := by
  obtain ⟨nm, mi, o', -, -, -, he⟩ := sweepMember_some.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, rfl⟩ := he
  rfl

theorem doneMember_src {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {o : MemOut TM} {ml' : Tbl NeedOrd} {c' : Cache} (h : doneMember T scc keep b ml c = some (o, ml', c')) :
    c'.nary = c.nary ∧ SrcAt T ⟨scc, ml, [], c, b, Kind.done, keep⟩ b o.str := by
  obtain ⟨nm, mi, o', hnm, hmi, ho, he⟩ := doneMember_some.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  refine ⟨rfl, rfl, rfl, nm, _, hnm, ?_, rfl⟩
  rw [Ev.env_member (T := T) (e := ⟨scc, ml, [], c, b, Kind.done, keep⟩) (fun hk => Kind.noConfusion hk) hmi]
  exact ho

end Drv
end Formalization.SkaModel.RunSpec
