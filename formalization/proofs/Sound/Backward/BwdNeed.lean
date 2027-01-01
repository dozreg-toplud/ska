import proofs.Sound.Backward.BwdDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): from the needs of an entry's environment to the needs of the table

The Hoon compiles SCC by SCC and each compile sees the needs that are there then, so the function-level theorems are at the needs of the entry's
environment, while the contract is at the needs of the table.  The forward side
has `OracleAt.need_le` (`proofs/Sound/Compile/FinProgTop.lean`).  These are the same steps for the backward side:

* `OracleBwd.need_le`: a backward oracle at a table of needs is one at a table that has fewer of them;
* `NeedDet.need_le`, `NeedDetT.need_le`: the two directions of (NEED-DET) at a table of needs give them at fewer,
  so the premises of the function-level theorems are those of the table. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {σ : Type}
variable {gul : Noun}

/-- A backward oracle at a table of needs is a backward oracle at a table that has fewer of them. -/
theorem OracleBwd.need_le {O : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
    {rts : Bell → Option Rets}
    (h : OracleBwd (gul := gul) O code need rts) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    OracleBwd (gul := gul) O code need' rts where
  args := fun st b nm x vals t a hb hx hv hr => h.args st b nm x vals t a hb hx (by
    cases hn : need' b with
    | none => simp [hn] at hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv) hr
  subj := h.subj
  soft := fun st b nm nd x y t a hb hn => h.soft st b nm nd x y t a hb (hle b nd hn)
  nok := h.nok
  rets := h.rets

/-- A backward oracle at a table of shapes is a backward oracle at a table that has fewer of them. -/
theorem OracleBwd.rets_le {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
    {rts rts' : Bell → Option Rets}
    (h : OracleBwd (gul := gul) O code need rts) (hle : ∀ b r, rts' b = some r → rts b = some r) :
    OracleBwd (gul := gul) O code need rts' :=
  { h with rets := h.rets.mono hle }

/-- (NEED-DET) at a table of needs gives it at fewer. -/
theorem NeedDet.need_le {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd} (h : NeedDet (gul := gul) code need)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : NeedDet (gul := gul) code need' :=
  fun b nm nd x y t m r hb hn => h b nm nd x y t m r hb (hle b nd hn)

/-- (NEED-DET) read backwards, at a table of needs, gives it at fewer. -/
theorem NeedDetT.need_le {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd} (h : NeedDetT (gul := gul) code need)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : NeedDetT (gul := gul) code need' :=
  fun b nm nd x y t m hb hn => h b nm nd x y t m hb (hle b nd hn)

end Formalization.SkaModel.RunSpec
