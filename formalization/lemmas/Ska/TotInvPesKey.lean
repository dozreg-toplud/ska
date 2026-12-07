import lemmas.Ska.DownParVPes
import lemmas.Ska.TotInvFinish

/-!
# `+coerce-soft` keeps `KeyDefFree` at the need `finPes` reads (track K2)

`downPar_finishLFCS2` (`Ska/DownParVEmit.lean`) asks `KeyDefFree` (written out) at the state
`+to-straight` is handed: at `pes = ~` the state of the stages itself, at a bell every state
`+coerce-soft` returns (`PesSt`, `Ska/DownParVPes.lean`).  Its premise `hK` asks it at EVERY need
`ned` and label `o`; this is FALSE as soon as `cond` has a key `k` below `re`: `+coerce-soft` at
`NeedOrd.this` of `Need.pair (Need.this k) Need.none` puts `k` into `req`, and its `+mono-try-call`
defines `k` by a `%mov` (`coerceSoftM_key_defd`, `not_pesSt_anyNeed`).  The fact holds at the need
`finPes` actually reads, `(bake nedFinal).1` of the stages:

* **`keyDefFree_pesSt_of_gxd`**: from the potential over `keyDK` of the need's registers (they are
  no definition and no key), at both values of `pes` (`kd_coerceSoftM` at `keyDK`, track K1b).
* **`keyDefFree_pesSt`**: at every `FinStages`, of `(bake nedFinal).1`, from `SoftDoneCnt` and
  `BakeRegs` (`gxd_finStages`); **`keyDefFree_pesSt_treap`** from `SoftCntSt` on treaps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`KeyDefFree` where `+to-straight` is handed, at both values of `pes`**, from the potential over
`keyDK` of the need it reads: at `~` the state itself; at a bell `+coerce-soft` counts the need to the
need it returns (`kd_coerceSoftM` at `keyDK`), so no definition is a key after it. -/
theorem keyDefFree_pesSt_of_gxd [MapKeys Map] {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)}
    {ned : Need} {o : Nat} {g : Comp.Gen Map} (hG : GXD (keyDK fun _ => false) g (flattenNeed ned)) :
    PesSt ring pes ned o g fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none := by
  rcases pes with _ | ⟨b, np⟩
  · exact (keyDefFree_of_gxd hG).1
  · intro x g' e
    exact (keyDefFree_of_gxd (gxd_of_kurT (kd_coerceSoftM (dAx_keyDK fun _ => false) b (ring b) np ned o)
      (X := fun _ => []) trivial e (by simpa using hG))).1

/-- **`hK` of `downPar_finishLFCS2` at the need `finPes` reads** (track K2): at every `FinStages`,
`KeyDefFree` where `+to-straight` is handed, at the residual need `(bake nedFinal).1` and the label
`nex.th.there` (as `downPar_finishLFCS2` calls it; `keyDefFree_pesSt_of_gxd` is at every label), from the count of `+soft-done` and `BakeRegs` (`gxd_finStages`). -/
theorem keyDefFree_pesSt [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    (hS : SoftDoneCnt (S := S) env snd tapS nm ord less) (hB : BakeRegs bake) :
    ∀ (nex : NextL S) (g1 : GenSf Map) (nedFinal : Need) (g2 : Comp.Gen Map) (g3 : GenSf Map) (g3' g4 : Comp.Gen Map),
      FinStages env snd tapS nm ord less bake nex g1 nedFinal g2 g3 g3' g4 →
      PesSt env.ring pes (bake nedFinal).1 nex.th.there g4 fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none :=
  fun _ _ _ _ _ _ _ hs => keyDefFree_pesSt_of_gxd (gxd_finStages hS hB hs)

/-- **`keyDefFree_pesSt` on treaps** (the glue's instance): from `SoftCntSt` and `BakeRegs`. -/
theorem keyDefFree_pesSt_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    (hC : SoftCntSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less) (hB : BakeRegs bake) :
    ∀ (nex : NextL S) (g1 : GenSf (Compiler.TreapMap Hoon.mugF)) (nedFinal : Need) (g2 : Comp.Gen (Compiler.TreapMap Hoon.mugF))
      (g3 : GenSf (Compiler.TreapMap Hoon.mugF)) (g3' g4 : Comp.Gen (Compiler.TreapMap Hoon.mugF)),
      FinStages env snd Compiler.TreapMap.tap nm ord less bake nex g1 nedFinal g2 g3 g3' g4 →
      PesSt env.ring pes (bake nedFinal).1 nex.th.there g4 fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none :=
  keyDefFree_pesSt (softDoneCnt_treap hC) hB

/-! ## `hK`'s shape at every need is false -/

/-- **`+coerce-soft` defines a key put into a need** (track K2): at `NeedOrd.this` the need
`Need.pair (Need.this k) Need.none` goes into `req` whole, and its `+mono-try-call` moves into `k`. -/
theorem coerceSoftM_key_defd {b : Bell} {rin : Option Noun} {g : Comp.Gen Map} {k o : Nat}
    (hk : k < g.re) (hd : g.drop = false) :
    ∃ x g', coerceSoftM b rin NeedOrd.this (Need.pair (Need.this k) Need.none) o g = some (x, g') ∧
      Defd g'.blocks k ∧ g'.cond = g.cond := by
  have hne : g.re + 1 + 1 ≠ k := by omega
  simp [coerceSoftM, coerceSoftW, softConsM, monoTryCall, monoTryLoop, emit, emir, oo, re, hd, hne,
    List.foldlM, bind, StateT.bind, pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]
  refine ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨(g.bo + 1, some 0),
    { par := [], body := [Pole.mov (g.re + 1 + 1) k], fin := Termin.hop (jmp0 o) }, Pole.mov (g.re + 1 + 1) k, ?_,
    rfl, rfl⟩, rfl⟩
  simp [HoonMap.get_put]

/-- **`hK`'s premise shape is false at every need** (track K2): at a state with a key `k` of `cond`
below `re`, not dropping, `+coerce-soft` at the bell `(b, NeedOrd.this)` of the need
`Need.pair (Need.this k) Need.none` defines the key `k`.  The `FinState`s of the corpus have such keys
(`checks/Ska/ArgKeyCheck.lean`, column 1), so `downPar_finishLFCS2`'s `hK` (at every `ned`, `o`) cannot
be discharged at `pes = some (b, NeedOrd.this)`; `keyDefFree_pesSt` is its form at the need `finPes`
reads. -/
theorem not_pesSt_anyNeed {ring : Bell → Option Noun} {b : Bell} {g : Comp.Gen Map} {k o : Nat}
    (hk : (HoonMap.get g.cond k).isSome = true) (hlt : k < g.re) (hd : g.drop = false) :
    ¬ PesSt ring (some (b, NeedOrd.this)) (Need.pair (Need.this k) Need.none) o g
      fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none := by
  intro h
  obtain ⟨x, g', e, hdk, hc⟩ := coerceSoftM_key_defd (Map := Map) (b := b) (rin := ring b) (o := o) hlt hd
  have h0 := h x g' e k hdk
  rw [hc] at h0
  rw [h0] at hk
  cases hk

#check @coerceSoftM_key_defd
#check @not_pesSt_anyNeed

#check @keyDefFree_pesSt_of_gxd
#check @keyDefFree_pesSt
#check @keyDefFree_pesSt_treap
#print axioms keyDefFree_pesSt_treap
#print axioms not_pesSt_anyNeed

end Raw
end SkaModel
end Formalization
