import lemmas.Ska.DownParVFin
import lemmas.Ska.RawStFin

/-!
# `DownPar` at `pes` a bell: `+coerce-soft` before `+to-straight` (track C3)

`finPes` at a bell runs `+coerce-soft` (`coerceSoftM`) and then `+to-straight`.  `+coerce-soft`
changes no old block and puts new blocks at fresh labels whose jumps pass nothing: `monoTryLoop`
ends its blocks in `jmp0` hops and a `clq` to `jmp0`s, and the fail block ends in `jumpOpR` (no
jump).  `NP` / `BTrip` cannot say so (they are clauses of all blocks), hence the triple `FreshNJ`.

* `FreshNJ` (fresh blocks that pass nothing, old ones kept) and its rules; `freshNJ_ofQM`.
* `freshNJ_monoTryLoop`, **`freshNJ_coerceSoftM`**; **`downParV_freshNJ`**: such a run keeps `DPV`.
* `PesSt` (a fact of the state `+to-straight` is handed at `pes`), **`finPes_downPar`** (both values
  of `pes`), **`downPar_finishLFCS2`** at any `pes` is in this file now (the `~` case was C2's).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A run that keeps the old blocks and puts fresh blocks that pass nothing**: from a state whose
labels are below `bo`, `bo` grows, the labels stay below it, every label below the old `bo` keeps its
block's parameters and end (or its lack of a block), and every block from the old `bo` on passes
nothing. -/
def FreshNJ {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', LabLt g → m g = some (x, g') → g.bo ≤ g'.bo ∧ LabLt g' ∧
    (∀ k, k < g.bo → SameAt k g.blocks g'.blocks) ∧
    ∀ k b, HoonMap.get g'.blocks k = some b → g.bo ≤ k → ∀ j ∈ getJmps b.fin, j.args = []

namespace FreshNJ

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : FreshNJ m) (hf : ∀ a, FreshNJ (f a)) :
    FreshNJ (m >>= f) := by
  intro g x g' hl h
  obtain ⟨a, g1, h1, h2⟩ := st_bind h
  obtain ⟨b1, l1, s1, n1⟩ := hm g a g1 hl h1
  obtain ⟨b2, l2, s2, n2⟩ := hf a g1 x g' l1 h2
  refine ⟨Nat.le_trans b1 b2, l2, fun k hk => (s1 k hk).trans (s2 k (Nat.lt_of_lt_of_le hk b1)), ?_⟩
  intro k b hb hk
  by_cases hk1 : k < g1.bo
  · cases e : HoonMap.get g1.blocks k with
    | none => rw [(s2 k hk1).2 e] at hb; cases hb
    | some b1' =>
      obtain ⟨b', hb', -, hf'⟩ := (s2 k hk1).1 b1' e
      rw [hb] at hb'; cases hb'
      rw [hf']; exact n1 k b1' e hk
  · exact n2 k b hb (Nat.le_of_not_lt hk1)

theorem pure' {α : Type} (a : α) : FreshNJ (pure a : CM Map α) := by
  intro g x g' hl h
  cases st_pure h
  exact ⟨Nat.le_refl _, hl, fun k _ => SameAt.refl _ _, fun k b hb hk => absurd (hl k b hb) (Nat.not_lt.mpr hk)⟩

theorem crash {α : Type} : FreshNJ (crashM : CM Map α) := fun _ _ _ _ h => by cases h

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : FreshNJ a) (hb : FreshNJ b) :
    FreshNJ (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A quiet step (no new label, every block keeps its parameters and end). -/
theorem ofQM {α : Type} {m : CM Map α} (hm : QM m) : FreshNJ m := by
  intro g x g' hl h
  have hq := hm.q g x g' h
  have s := sameAt_of_quiet hq hl
  refine ⟨Nat.le_of_eq hq.2.symm, fun k b hb => ?_, fun k _ => s k, fun k b hb hk => ?_⟩
  · cases e : HoonMap.get g.blocks k with
    | none => rw [(s k).2 e] at hb; cases hb
    | some b0 => rw [hq.2]; exact hl k b0 e
  · cases e : HoonMap.get g.blocks k with
    | none => rw [(s k).2 e] at hb; cases hb
    | some b0 => exact absurd (hl k b0 e) (Nat.not_lt.mpr hk)

/-- `+emit` of a block whose jumps pass nothing. -/
theorem emit' {b : Blob} (hb : ∀ j ∈ getJmps b.fin, j.args = []) : FreshNJ (emit b : CM Map Nat) := by
  intro g x g' hl h
  rw [emit_apply] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have get_lt : ∀ k, k < g.bo → HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := fun k hk => by
    simp only [Gen.emitted]; split
    · rfl
    · rw [HoonMap.get_put, if_neg (by omega)]
  refine ⟨by simp [Gen.emitted], fun k b' hb' => ?_, fun k hk => sameAt_of_get (get_lt k hk), fun k b' hb' hk => ?_⟩
  · simp only [Gen.emitted] at hb' ⊢
    split at hb'
    · have := hl k b' hb'; omega
    · rw [HoonMap.get_put] at hb'; split at hb'
      · omega
      · have := hl k b' hb'; omega
  · simp only [Gen.emitted] at hb'
    split at hb'
    · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)
    · rw [HoonMap.get_put] at hb'; split at hb'
      · cases hb'; exact hb
      · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)

theorem foldlM' {α β : Type} {F : α → β → CM Map α} (hF : ∀ a b, FreshNJ (F a b)) :
    ∀ (l : List β) (init : α), FreshNJ (l.foldlM F init : CM Map α)
  | [], init => by rw [List.foldlM_nil]; exact pure' init
  | b :: l, init => by rw [List.foldlM_cons]; exact bind' (hF init b) fun a => foldlM' hF l a

end FreshNJ

theorem freshNJ_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat), FreshNJ (monoTryLoop fail ned r o : CM Map Nat)
  | Need.none, r, o => by unfold monoTryLoop; exact FreshNJ.pure' _
  | Need.this rn, r, o => by
    unfold monoTryLoop
    exact FreshNJ.ite' _ FreshNJ.crash (FreshNJ.emit' fun j hj => by simp [getJmps] at hj; subst hj; rfl)
  | Need.pair h t, r, o => by
    unfold monoTryLoop
    exact FreshNJ.bind' (FreshNJ.ofQM QM.re') fun rt => FreshNJ.bind' (FreshNJ.ofQM QM.re') fun rh =>
      FreshNJ.bind' (freshNJ_monoTryLoop fail t rt o) fun ot =>
      FreshNJ.bind' (freshNJ_monoTryLoop fail h rh ot) fun oh =>
      FreshNJ.bind' (FreshNJ.emit' fun j hj => by simp [getJmps] at hj; subst hj; rfl) fun os =>
      FreshNJ.emit' fun j hj => by simp [getJmps] at hj; rcases hj with rfl | rfl <;> rfl
  | Need.both rn h t, r, o => by
    unfold monoTryLoop
    exact FreshNJ.bind' (FreshNJ.ofQM QM.re') fun rt => FreshNJ.bind' (FreshNJ.ofQM QM.re') fun rh =>
      FreshNJ.bind' (freshNJ_monoTryLoop fail t rt o) fun ot =>
      FreshNJ.bind' (freshNJ_monoTryLoop fail h rh ot) fun oh =>
      FreshNJ.ite' _ FreshNJ.crash
        (FreshNJ.bind' (FreshNJ.emit' fun j hj => by simp [getJmps] at hj; subst hj; rfl) fun os =>
          FreshNJ.emit' fun j hj => by simp [getJmps] at hj; rcases hj with rfl | rfl <;> rfl)

theorem jumpOpR_noJmp (b : Bell) (rin : Option Noun) (pes : Option Nat) (subV : List Nat) :
    getJmps (jumpOpR b rin pes subV) = [] := by
  unfold jumpOpR; split <;> rfl

/-- **`+coerce-soft` keeps the old blocks and puts fresh blocks that pass nothing.** -/
theorem freshNJ_coerceSoftM (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) :
    FreshNJ (coerceSoftM b rin np ned o : CM Map (Need × Nat)) := by
  unfold coerceSoftM
  exact FreshNJ.bind' (FreshNJ.ofQM (qm_coerceSoftW _ _ _)) fun ⟨nd, req⟩ => FreshNJ.bind' (FreshNJ.ofQM QM.get')
    fun g => FreshNJ.ite' _ (FreshNJ.pure' _) (FreshNJ.bind' (FreshNJ.ofQM (qm_softConsM _ _ _ _)) fun ⟨kon, rub⟩ =>
      FreshNJ.bind' (FreshNJ.emit' fun j hj => by rw [jumpOpR_noJmp] at hj; cases hj) fun fail =>
        FreshNJ.bind' (FreshNJ.foldlM' (fun _ _ => freshNJ_monoTryLoop _ _ _ _) _ _) fun _ => FreshNJ.pure' _)

/-- **A `FreshNJ` run keeps `DPV`** from a state whose labels and jump targets are below `bo`. -/
theorem downParV_freshNJ {α : Type} {m : CM Map α} (hm : FreshNJ m) {g g' : Comp.Gen Map} {x : α}
    {V : Nat → List Nat} (h : m g = some (x, g')) (hd : DownParV g.blocks V) (hl : LabLt g) (hj : JmpLt g) :
    DownParV g'.blocks V := by
  obtain ⟨-, -, s, n⟩ := hm g x g' hl h
  refine downParV_grow hd (fun k b hb => s k (hl k b hb)) (fun y b j hb hj' => s _ (hj y b j hb hj'))
    (fun _ _ _ h => h) fun y b' j hb' hn hj' => ?_
  by_cases hy : y < g.bo
  · rw [(s y hy).2 hn] at hb'; cases hb'
  · exact safeV_nil fun r hr => by rw [n y b' hb' (Nat.le_of_not_lt hy) j hj'] at hr; cases hr

/-- A fact of the state `+to-straight` is handed at `pes`: the state itself at `~`, every state
`+coerce-soft` returns at a bell (`FinPesSt` is the instance at `RawSt`). -/
def PesSt (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need) (o : Nat)
    (g : Comp.Gen Map) (P : Comp.Gen Map → Prop) : Prop :=
  match pes with
  | Option.none => P g
  | some (b, np) => ∀ x g', coerceSoftM b (ring b) np ned o g = some (x, g') → P g'

/-- **`finPes` keeps `DownPar`** at both values of `pes`, given `RawSt` and the renaming fact at the
state `+to-straight` is handed. -/
theorem finPes_downPar {ring : Bell → Option Noun} {pes : Option (Bell × NeedOrd)} {ned : Need} {o : Nat}
    {g : Comp.Gen Map} {c : Straight Map} (h : finPes ring pes ned o g = some c) (hR : FinPesSt ring pes ned o g)
    (hp : DownPar g.blocks) (hl : LabLt g) (hj : JmpLt g)
    (hU : PesSt ring pes ned o g fun g' => UnproxyArgPar g'.cond g'.blocks) : DownPar c.blocks := by
  rcases pes with _ | ⟨b, np⟩
  · exact finPes_none_downPar h hR hp hU
  · obtain ⟨⟨⟨nd, first⟩, g'⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
    have dp := downParV_freshNJ (freshNJ_coerceSoftM _ _ _ _ _) e (downParV_nil_iff.mpr hp) hl hj
    exact toStraightF_downPar h (hR _ _ e) (downParV_nil_iff.mp dp) (hU _ _ e)

/-- `ArgNoKey` is kept by a `FreshNJ` run that keeps `cond`. -/
theorem argNoKey_freshNJ {α : Type} {m : CM Map α} (hm : FreshNJ m) (hc : KC m) {g g' : Comp.Gen Map} {x : α}
    (h : m g = some (x, g')) (hl : LabLt g) (hA : ArgNoKey g.cond g.blocks) : ArgNoKey g'.cond g'.blocks := by
  obtain ⟨-, -, s, n⟩ := hm g x g' hl h
  rw [hc.keep g x g' h]
  intro y b j r hb hj hr
  by_cases hy : y < g.bo
  · cases e : HoonMap.get g.blocks y with
    | none => rw [(s y hy).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b', hb', -, hf⟩ := (s y hy).1 b0 e
      rw [hb] at hb'; cases hb'
      rw [hf] at hj
      exact hA y b0 j r e hj hr
  · rw [n y b hb (Nat.le_of_not_lt hy) j hj] at hr; cases hr

variable {S : Type} [HoonSet S]

/-- **`DownPar` of the n-ary soft straight, at both values of `pes`**, from `DPV` with the soft map's
virtual parameters where `+soft-done` starts (`RunEndDPV`), what `+soft-done` owes (`SoftDoneDP`), `SoftDoneSt` (a theorem on treaps), and the
renaming facts: O41's `KeyDefFree` (written out) at the state `+to-straight` is handed (after
`+coerce-soft` at a bell), and `ArgNoKey` (executed) at the state handed to `finPes`. -/
theorem downPar_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c)
    (hS : SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less)
    (hE : RunEndDPV (S := S) (Map := Map) env snd nm ord less)
    (hD : SoftDoneDP (S := S) (Map := Map) env snd tapS nm ord less)
    (hK : ∀ g4 ned o, FinState (S := S) env snd tapS nm ord less bake g4 →
      PesSt env.ring pes ned o g4 fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none)
    (hA : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → ArgNoKey g4.cond g4.blocks) :
    DownPar c.blocks := by
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  obtain ⟨⟨nedFinal, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  have hF : FinState (S := S) env snd tapS nm ord less bake g4 := ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩
  obtain ⟨dp, R⟩ := downPar_finState hS hE hD hF
  have hR := runLFSt_of_softDone (bake := bake) (pes := pes) hS nex g1 nedFinal g2 u g3 g3' u' g4 h1 h2 h3 h4 h5
  have hj : JmpLt g4 := fun k b j hb hj => R.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  refine finPes_downPar h hR dp R.lab hj ?_
  have hK4 := hK g4 (bake nedFinal).1 nex.th.there hF
  rcases pes with _ | ⟨b, np⟩
  · exact unproxyArgPar_of hK4 (hA g4 hF)
  · intro x g' e
    exact unproxyArgPar_of (hK4 x g' e)
      (argNoKey_freshNJ (freshNJ_coerceSoftM _ _ _ _ _) (nrk_coerceSoftM _ _ _ _ _).kc e R.lab (hA g4 hF))

#check @FreshNJ
#check @FreshNJ.bind'
#check @FreshNJ.ofQM
#check @FreshNJ.emit'
#check @freshNJ_monoTryLoop
#check @freshNJ_coerceSoftM
#check @downParV_freshNJ
#check @PesSt
#check @finPes_downPar
#check @argNoKey_freshNJ
#check @downPar_finishLFCS2
#print axioms finPes_downPar
#print axioms downPar_finishLFCS2

end Raw
end SkaModel
end Formalization
