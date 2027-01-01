import proofs.Model.Ska.MemberSweep
import proofs.Model.Ska.Rets

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The tables of the driver of `+compile-scc-in`, and the cover of `rets.cache`

The first definitions of the model of the driver (`FinEnvDef.lean`), in a file of their own that imports only the
model: the maps of the driver as lists (`Tbl`, `get`, `put`), what the driver reads of `long-ska` and of
`jets-hot` (`Tab`), `comp-cache` as the driver reads it (`Cache`), `(~(got by rets.cache) b)` of `member`
(`mineOf`), and the cover of `rets.cache` (`RetsCover`, `RetsCoverU`, `RetsCoverAll`): what `member` and
`+callee-rets` find in the table of shapes.  The facts about the table of shapes that the model driver compiles
with (`proofs/Total/RetsDrv.lean`) are stated on these and do not need the laws of `+run`. -/

namespace Formalization.SkaModel

open Nock

/-- **A `%3`, `%4` or `%5` stands where the goal `%done` reaches**: at the root, in a branch of a `%6`, as the
second formula of a `%7`, under a hint or a `%mean`. -/
def tailAtom : Nomm → Bool
  | Nomm.n3 _ => true
  | Nomm.n4 _ => true
  | Nomm.n5 _ _ => true
  | Nomm.n6 _ q r => tailAtom q || tailAtom r
  | Nomm.n7 _ q => tailAtom q
  | Nomm.n11s _ q _ => tailAtom q
  | Nomm.n11d _ _ q _ => tailAtom q
  | Nomm.mean _ _ q _ _ => tailAtom q
  | _ => false

end Formalization.SkaModel

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- A map of the driver by bell, as a list: the first entry of a bell is its value. -/
abbrev Tbl (α : Type) := List (Bell × α)

/-- `~(get by m)`. -/
def get {α : Type} : Tbl α → Bell → Option α
  | [], _ => Option.none
  | (k, v) :: l, b => if k = b then some v else get l b

/-- `~(put by m)`. -/
def put {α : Type} (l : Tbl α) (b : Bell) (v : α) : Tbl α := (b, v) :: l

/-- **What the driver reads of `long-ska` and of `jets-hot`.**  `code`, `flag`: the nomm and `pure` of an entry
of `code.long-ska`; `inl`: the nomm that `member` compiles, `(inlined b ..)`; `cole`: `call.cole.jets.long-ska`; `hot`: the need of the hot jet of the bell's ring,
`(biff rin ~(get by jets-hot))`; `calls`: `calls.long-ska`; `held`: the entry of the bell in `held.long-ska`,
`(~(gut by held.long-ska) b [| |])`, the two capes `[hel fre]`: what every call site holds of the bell's subject
(the held rule: `member` makes the `hel` of its `$lore` of it) and what every call site makes anew for the call
(the made-anew rule: `+held-out` and `+full-ord` read it). -/
structure Tab where
  code : Bell → Option Nomm
  inl : Bell → Option Nomm
  flag : Bell → Option Bool
  cole : Bell → Option Ring
  hot : Bell → Option NeedOrd
  calls : Bell → List Bell
  held : Bell → Cape × Cape

/-- `comp-cache` as the driver reads it: `nary.cache`, `sure.cache` and `rets.cache` (the shapes of the
products of `nary`, written by `+rets-scc` before the SCC is compiled). -/
structure Cache where
  nary : Tbl (Straight TM)
  sure : Tbl NeedOrd
  rets : Tbl Rets

/-- `(~(got by rets.cache) b)` of `member` (the Hoon's `=.  mine.gen`): `none` is its crash. -/
def mineOf (c : Cache) (b : Bell) : Option Rets := get c.rets b

/-- **`rets.cache` covers the compiles of the members `bs`**: it has each of them (`mine.gen` of `member`,
`(~(got by rets.cache) b)`) and every callee by direct call of their inlined nomm (`+callee-rets`, the crash
`%rets-missing-callee`), and the shape of a member whose inlined nomm hands back an atom at a returning leaf is
`~` (`tail`: the asserts `?>  =(~ mine)` of `+run` at `[%3]`, `[%4]`, `[%5]` toward the goal `%done`).  `+rets-scc`
runs in front of the compile of an SCC and leaves this (`retsAll_good`, `proofs/Sound/Rets/RetsPlan.lean`;
`RetsGood.tailAtom_one`, `proofs/Sound/Rets/RetsLeaf.lean`); the driver never writes `rets.cache`, so it holds at
every cache of the compile (`RetsCover.of_rets`). -/
structure RetsCover (T : Tab) (c : Cache) (bs : List Bell) : Prop where
  mine : ∀ b, b ∈ bs → ∃ r, mineOf c b = some r
  kids : ∀ b, b ∈ bs → ∀ nm, T.inl b = some nm → ∀ k, k ∈ nommCallees nm → ∃ r, get c.rets k = some r
  tail : ∀ b, b ∈ bs → ∀ mi nm, mineOf c b = some mi → T.inl b = some nm → tailAtom nm = true → mi = Rets.one

/-- The same for `+compile-unary` of `func`: the callees by direct call of its nomm as written. -/
def RetsCoverU (T : Tab) (c : Cache) (func : Bell) : Prop :=
  ∀ nm, T.code func = some nm → ∀ k, k ∈ nommCallees nm → ∃ r, get c.rets k = some r

/-- **The cover at every bell with code**: `Drv.RetsCover` at every list of bells of the code table.  It is what
the instance has of the cache it hands to the driver (`rets` is `+rets-scc` at the SCC of every bell of the code
table, `Total.drvRets_coverAll`). -/
def RetsCoverAll (T : Tab) (c : Cache) : Prop :=
  ∀ l : List Bell, (∀ b, b ∈ l → ∃ m, T.code b = some m) → RetsCover T c l

theorem RetsCoverAll.of_rets {T : Tab} {c c' : Cache} (h : RetsCoverAll T c) (hr : c'.rets = c.rets) :
    RetsCoverAll T c' := fun l hl =>
  ⟨fun b hb => by unfold mineOf; rw [hr]; exact (h l hl).mine b hb,
    fun b hb nm hnm k hk => by rw [hr]; exact (h l hl).kids b hb nm hnm k hk,
    fun b hb mi nm hm hnm ht => (h l hl).tail b hb mi nm (by unfold mineOf at hm ⊢; rw [← hr]; exact hm) hnm ht⟩

theorem RetsCover.of_rets {T : Tab} {c c' : Cache} {bs : List Bell} (h : RetsCover T c bs) (hr : c'.rets = c.rets) :
    RetsCover T c' bs :=
  ⟨fun b hb => by unfold mineOf; rw [hr]; exact h.mine b hb, fun b hb nm hnm k hk => by rw [hr]; exact h.kids b hb nm hnm k hk,
    fun b hb mi nm hm hnm ht => h.tail b hb mi nm (by unfold mineOf at hm ⊢; rw [← hr]; exact hm) hnm ht⟩

theorem RetsCover.sub {T : Tab} {c : Cache} {bs bs' : List Bell} (h : RetsCover T c bs) (hs : ∀ b, b ∈ bs' → b ∈ bs) :
    RetsCover T c bs' :=
  ⟨fun b hb => h.mine b (hs b hb), fun b hb => h.kids b (hs b hb), fun b hb => h.tail b (hs b hb)⟩

theorem RetsCoverU.of_rets {T : Tab} {c c' : Cache} {func : Bell} (h : RetsCoverU T c func) (hr : c'.rets = c.rets) :
    RetsCoverU T c' func :=
  fun nm hnm k hk => by rw [hr]; exact h nm hnm k hk

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization.SkaModel

open RunSpec

/-- The reader of `rets.cache` in the model of `+rets-scc` is the reader of the driver's tables. -/
theorem rget_eq_get : ∀ (r : RTbl) (b : Bell), rget r b = Drv.get r b
  | [], _ => rfl
  | (k, v) :: l, b => by
    show (if k = b then some v else rget l b) = (if k = b then some v else Drv.get l b)
    rw [rget_eq_get l b]

end Formalization.SkaModel
