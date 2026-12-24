import lemmas.Bwd.BwdDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part seventeen: from the needs of an entry's environment to the needs of the table (track BWD, run
one, 2026-12-22)

The Hoon compiles SCC by SCC and each compile sees the needs that are there then, so the function-level theorems
(`finBwd_of_blaw`, `finMonoBwd_of_blaw`, `BwdTop.lean`) conclude `FinBwd env.need ..`, at the needs of the entry's
environment, while the recursion `prog_bwd` takes `FinBwd P.need ..`, at the needs of the table.  The forward side
has `OracleAt.need_le` (`lemmas/Fin/FinProgTop.lean`); these are the twins:

* `OracleBwd.need_le`: a backward oracle at a table of needs is one at a table that has fewer of them;
* `FinBwd.need_le`, `FinMonoBwd.need_le`: (BWD) of a straight at fewer needs gives it at more;
* `NeedDet.need_le`, `NeedDetT.need_le`: the two directions of (NEED-DET) at a table of needs give them at fewer,
  so the premises of the function-level theorems are those of the table. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {σ : Type}
variable {gul : Noun}

/-- A backward oracle at a table of needs is a backward oracle at a table that has fewer of them. -/
theorem OracleBwd.need_le {O : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
    (h : OracleBwd (gul := gul) O code need) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    OracleBwd (gul := gul) O code need' where
  args := fun st b nm x vals t a hb hx hv hr => h.args st b nm x vals t a hb hx (by
    cases hn : need' b with
    | none => simp [hn] at hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv) hr
  subj := h.subj
  soft := fun st b nm nd x y t a hb hn => h.soft st b nm nd x y t a hb (hle b nd hn)
  nok := h.nok

/-- **(BWD) of a straight at the needs of its environment is (BWD) at the needs of the table.** -/
theorem FinBwd.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwd (gul := gul) need' code b nm str) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    FinBwd (gul := gul) need code b nm str := by
  intro σ O st trace subj vals hO hT hF hx hv hr
  exact h O st trace subj vals (hO.need_le hle) hT hF hx hv hr

/-- The same at `mono` `&`. -/
theorem FinMonoBwd.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwd (gul := gul) need' code nm str) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    FinMonoBwd (gul := gul) need code nm str := by
  intro σ O st trace subj hO hT hF hr
  exact h O st trace subj (hO.need_le hle) hT hF hr

/-- (NEED-DET) at a table of needs gives it at fewer. -/
theorem NeedDet.need_le {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd} (h : NeedDet (gul := gul) code need)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : NeedDet (gul := gul) code need' :=
  fun b nm nd x y t m r hb hn => h b nm nd x y t m r hb (hle b nd hn)

/-- (NEED-DET) read backwards, at a table of needs, gives it at fewer. -/
theorem NeedDetT.need_le {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd} (h : NeedDetT (gul := gul) code need)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : NeedDetT (gul := gul) code need' :=
  fun b nm nd x y t m hb hn => h b nm nd x y t m hb (hle b nd hn)

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms FinBwd.need_le
open Formalization.SkaModel.RunSpec in
#print axioms FinMonoBwd.need_le
open Formalization.SkaModel.RunSpec in
#print axioms NeedDetT.need_le
