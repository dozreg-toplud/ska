import lemmas.Ska.DownParVEmit
import lemmas.Ska.DefFirstRunStraight
import lemmas.Ska.TotInvFinish
import lemmas.Ska.RawStRunLCH
import lemmas.Ska.UnaryRunDI

/-!
# The clauses of `TotInv` at the whole-subject finish from the end of its run (track U1, 2026-12-07)

`Glue.TotFacts` (`Glue/DireMap.lean`) asks five clauses of the straight of `finishLUCH env snd nm`
(`+compile-unary`, the whole-subject finish): `ParNodup`, `DownPar`, `DefFirst`, `DefOnceR` and
`ReadsLoop`.  `finishLUCH` is the run `runLCH env snd true` toward `%done` from `gen0`, `+kerf`, and
`+to-straight` (`toStraightF`, which is `finPes _ ~`): no soft map, no `+soft-done`, no `+coerce-lazy`,
no pessimized need.  So the four run-level clauses are INSTANCES of the soft finish's lemmas at the end
(`finPes` at `~`), and what stays open is one record of facts of the state `+to-straight` is handed:

* `LUFin env snd nm o sub g`: `g` is that state (`+kerf`'s block `o` and register `sub`);
  `luFin_of` (every straight of `finishLUCH` comes from one), `rawSt_luFin` (`RawSt`, THEOREM: `runLUSt`);
* **`cnt_luFin`** (track U2, THEOREM at no ring): the count `GXD (keyDK _) g []` there, from
  `keyDK_runLCH` (`kur_runH`, the second instance of the run calculus) and `+kerf` (`kur_kerfD`);
* **`downPar_luFin`** (track U3, `Ska/UnaryRunDI.lean`, THEOREM at no ring from the open steps at `DI`,
  `UnaryDIOpen`: the run facts of `+sect` at the whole-subject run's history, OPEN; `MonoKeep` at `DI` is the
  theorem `monoKeep_DI` since track U5):
  `DownPar` there (plugged in by track U4);
* **`LUEnd g o`** (OPEN; the soft finish's counterparts in brackets): `ArgNoKey` [executed at the
  `FinState`], no defined register live at `o` modulo `unproxy` [`DFRunEnd`, O49].

The count alone gives THREE facts: `ParNodup` of the blocks (`parNodup_of_gxd`: `defD` counts every
parameter), `DefUniq` (`du_of_gxd`) and `KeyDefFree` (`keyDefFree_of_gxd`).  Then:

* `parNodup_toStraightF_gxd` (`finPes_none_parNodup`), `defOnceR_toStraightF_gxd`
  (`defOnceR_finPes_none`), `downPar_toStraightF_gxd` (`toStraightF_downPar`, `unproxyArgPar_of`),
  `defFirst_toStraightF_raw` (`defFirst_finPes` at `~`);
* **`totParts_finishLUCH`**: the four clauses of the straight from `LUEnd` at every `LUFin` and
  `UnaryDIOpen`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-! ## The state `+to-straight` is handed -/

/-- **The state the whole-subject finish hands to `+to-straight`**: `+compile-unary`'s run toward
`%done` from `gen0` (`runLCH .. true`), then `+kerf` (its block `o`, its register `sub`). -/
def LUFin (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (o sub : Nat) (g : Comp.Gen Map) : Prop :=
  ∃ (nex : NextL S) (g1 : Comp.Gen Map),
    runLCH (S := S) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1) ∧
    kerf nex g1 = some ((o, sub), g)

/-- Every straight of `finishLUCH` is `+to-straight` at an `LUFin` state. -/
theorem luFin_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {c : Straight Map}
    (h : finishLUCH (S := S) env snd nm = some c) :
    ∃ o sub g, LUFin (S := S) env snd nm o sub g ∧ toStraightF g.cond g.blocks (Need.this sub) o = some c := by
  unfold finishLUCH at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨o, sub, g2, ⟨nex, g1, h1, h2⟩, h⟩

/-- **`RawSt` at an `LUFin` state** (`runLUSt`, track O13). -/
theorem rawSt_luFin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {o sub : Nat} {g : Comp.Gen Map}
    (h : LUFin (S := S) env snd nm o sub g) : RawSt g.blocks := by
  obtain ⟨nex, g1, h1, h2⟩ := h
  exact runLUSt env snd nm nex g1 _ g h1 h2

/-- **The count over `keyDK` at the state the whole-subject finish hands to `+to-straight`** (no ring;
track U2): every register defined once, none a key of `cond`, none at or above `re`.  The run's end by
`keyDK_runLCH`, then `+kerf` (`kur_kerfD`), which consumes the result's tree. -/
theorem cnt_luFin [MapKeys Map] {env : CallEnv} (hr : ∀ b, env.ring b = Option.none) {snd : Nomm → NeedOrd → Bool}
    {nm : Nomm} {o sub : Nat} {g : Comp.Gen Map} (h : LUFin (S := S) env snd nm o sub g) :
    GXD (keyDK fun _ => false) g [] := by
  obtain ⟨nex, g1, h1, h2⟩ := h
  have G := gxd_of_kurT (kur_kerfD (dAx_keyDK (fun _ => false)) nex) trivial h2
    (by show GXD (keyDK fun _ => false) g1 ([] ++ sarR nex.laz); simpa using keyDK_runLCH env hr snd nm h1)
  exact gxd_sub G fun y => by simp

/-- **The open facts of the state the whole-subject finish hands to `+to-straight`** (named premise;
the soft finish has them through `+soft-done`): no argument of a jump a key of `cond`, and no register
with a definition live at the entry `o` modulo `unproxy`.  The count over `keyDK` was its field `cnt`
until track U2 (now the theorem `cnt_luFin`, at no ring), `DownPar` its field `downPar` until track U4
(now `downPar_luFin`, track U3, from the open steps at `DI`, `UnaryDIOpen`). -/
structure LUEnd [MapKeys Map] (g : Comp.Gen Map) (o : Nat) : Prop where
  argNoKey : ArgNoKey g.cond g.blocks
  noDefLive : NoDefLive (unpM g) o

/-! ## The count gives `ParNodup` -/

/-- **Distinct parameters from the count of definitions**: `defD` counts every parameter of every
block (`blockDefs` starts with `par`). -/
theorem parNodup_of_gxd [MapKeys Map] {g : Comp.Gen Map} {l : List Nat} (h : GXD defD g l) :
    Opt.ParNodup g.blocks := by
  intro o b hb
  refine List.nodup_iff_count.mpr fun y => ?_
  have h1 := sar_count_le_dc hb y
  have h2 := h y
  have h3 : b.par.count y ≤ (blockDefs b).count y := by
    unfold blockDefs; rw [List.count_append]; omega
  simp only [defD] at h2
  omega

/-! ## The clauses at `+to-straight` -/

section ToStraight
variable [MapKeys Map] {g : Comp.Gen Map} {ned : Need} {o : Nat} {c : Straight Map}

/-- **`ParNodup` of `+to-straight`'s straight from the count** (`finPes_none_parNodup`). -/
theorem parNodup_toStraightF_gxd (hG : GXD (keyDK fun _ => false) g [])
    (h : toStraightF g.cond g.blocks ned o = some c) : Opt.ParNodup c.blocks :=
  finPes_none_parNodup (ring := fun _ => Option.none) (parNodup_of_gxd (gxd_defD_keyList hG))
    (keyDefFree_par (keyDefFree_of_gxd hG).1) h

/-- **`DefOnceR` of `+to-straight`'s straight from the count** (`defOnceR_finPes_none`). -/
theorem defOnceR_toStraightF_gxd (hG : GXD (keyDK fun _ => false) g [])
    (h : toStraightF g.cond g.blocks ned o = some c) : Opt.DefOnceR c.blocks :=
  defOnceR_finPes_none (ring := fun _ => Option.none) (du_of_gxd (gxd_defD_keyList hG)).1 (keyDefFree_of_gxd hG).1 h

/-- **`DownPar` of `+to-straight`'s straight** from `RawSt`, `DownPar` and `ArgNoKey` of the blocks and
the count (`toStraightF_downPar`, its renaming fact by `unproxyArgPar_of`). -/
theorem downPar_toStraightF_gxd (hG : GXD (keyDK fun _ => false) g []) (hR : RawSt g.blocks)
    (hD : Opt.DownPar g.blocks) (hA : ArgNoKey g.cond g.blocks)
    (h : toStraightF g.cond g.blocks ned o = some c) : Opt.DownPar c.blocks :=
  toStraightF_downPar h hR hD (unproxyArgPar_of (keyDefFree_of_gxd hG).1 hA)

/-- **`DefFirst` of `+to-straight`'s straight** (`defFirst_finPes` at `~`). -/
theorem defFirst_toStraightF_raw (hN : NoDefLive (unpM g) o) (hR : RawSt g.blocks)
    (h : toStraightF g.cond g.blocks ned o = some c) : Opt.DefFirst c.blocks :=
  defFirst_finPes (Map := Map) (ring := fun _ => Option.none) (pes := (Option.none : Option (Bell × NeedOrd)))
    (by rw [finPes_none]; exact h) hN hR trivial

end ToStraight

/-! ## The whole-subject finish -/

/-- **`ParNodup` and `DefOnceR` of the whole-subject straight** (no ring; track U2): THEOREMS, from the
count at the state its finish hands to `+to-straight` (`cnt_luFin`). -/
theorem parNodup_defOnceR_finishLUCH [MapKeys Map] {env : CallEnv} (hr : ∀ b, env.ring b = Option.none)
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {c : Straight Map} (h : finishLUCH (S := S) env snd nm = some c) :
    Opt.ParNodup c.blocks ∧ Opt.DefOnceR c.blocks := by
  obtain ⟨o, sub, g, hF, hs⟩ := luFin_of h
  have G := cnt_luFin hr hF
  exact ⟨parNodup_toStraightF_gxd G hs, defOnceR_toStraightF_gxd G hs⟩

/-- **The four run-level clauses of `TotInv` at the whole-subject finish** (`ParNodup`, `DownPar`,
`DefFirst`, `DefOnceR`) from `LUEnd` at the state it hands to `+to-straight` (`RawSt` there is
`rawSt_luFin`, the count `cnt_luFin`; no ring) and (track U3, plugged in by U4) the open steps at `DI`
(`UnaryDIOpen`), which give `DownPar` there (`downPar_luFin`). -/
theorem totParts_finishLUCH [MapKeys Map] {env : CallEnv} (hr : ∀ b, env.ring b = Option.none)
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {c : Straight Map} (h : finishLUCH (S := S) env snd nm = some c) (hO : UnaryDIOpen S Map)
    (hE : ∀ o sub (g : Comp.Gen Map), LUFin (S := S) env snd nm o sub g → LUEnd g o) :
    Opt.ParNodup c.blocks ∧ Opt.DownPar c.blocks ∧ Opt.DefFirst c.blocks ∧ Opt.DefOnceR c.blocks := by
  obtain ⟨o, sub, g, hF, hs⟩ := luFin_of h
  have E := hE o sub g hF
  have R := rawSt_luFin hF
  have G := cnt_luFin hr hF
  have D : Opt.DownPar g.blocks := by
    obtain ⟨nex, g1, h1, h2⟩ := hF
    exact downPar_luFin hO hr h1 h2
  exact ⟨parNodup_toStraightF_gxd G hs, downPar_toStraightF_gxd G R D E.argNoKey hs,
    defFirst_toStraightF_raw E.noDefLive R hs, defOnceR_toStraightF_gxd G hs⟩

#check @LUFin
#check @luFin_of
#check @rawSt_luFin
#check @cnt_luFin
#check @LUEnd
#check @parNodup_defOnceR_finishLUCH
#check @parNodup_of_gxd
#check @parNodup_toStraightF_gxd
#check @defOnceR_toStraightF_gxd
#check @downPar_toStraightF_gxd
#check @defFirst_toStraightF_raw
#check @totParts_finishLUCH
#print axioms totParts_finishLUCH
#print axioms parNodup_defOnceR_finishLUCH

end Raw
end SkaModel
end Formalization
