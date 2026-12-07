import lemmas.Glue.Assemble15
import lemmas.Ska.ShapeDone

/-!
# An n-ary class that admits the reference's bake (track B1, LEDGER 9 M5)

Every n-ary part of `FN15` asks NOTHING BAKED, `∀ ned, bake ned = (ned, [])`, at every need, while
the reference's bake (`DOf`) is `+bake-need` at the bell's sock, which bakes at some needs: so
`inFrag` at `FN15` is false on real code (T7, 69 of 87 keys).  But the final pass applies the bake
at ONE need, the registers `needOrdAllocRegs ord` allocates (shape `ord`), and `+bake-need` bakes
nothing there when `ord` is a fixed point of `+bake-need-ord` under the sock (`bakeGo_fix`), which
the table's shape is at all 241 keys of the corpus (`checks/Glue/BakeTabCheck.lean`).

* `bakeGo_fix`, `bakeNeed_fix`: `+bake-need` is the identity at a need whose shape `+bake-need-ord`
  keeps.
* `finishLFC_bake_congr`: the n-ary final pass reads its bake at the shape `ord` only.
* `bakeN B C`: the n-ary class `C` (read at the empty bake) with every bake that `B` admits.
  `FN15` is the instance at the empty bake (`bakeN_emptyB_iff`); `FN16 = bakeN SockB (FN15 ..)`
  admits the reference's bake too.
* `classLeavesH_bakeN`: the class facts of `C` give those of `bakeN B C` at every shape where the
  bake is the identity (`BakeFix`); where it bakes, the named premise `BakedLeaves` (EXECUTED: the
  compiler's own final pass bakes at 3 of 501 `%done` compiles, `checks/Ska/BakeDoneCheck.lean`, and
  the contract with the immediates agrees there; the reference never bakes on the corpus).
  `BakedLeaves` holds at the empty bake (`bakedLeaves_emptyB`), so `classLeaves15_of` is its instance.
* `classLeaves16_of`: the class facts of the pair `FM15`, `FN16`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- **`+bake-need`'s loop is the identity at a need whose shape `+bake-need-ord` keeps.** -/
theorem bakeGo_fix : ∀ (n : Need) (k : Sock) (imm : List (Nat × Noun)),
    bakeNeedOrd (needToOrd n) k = needToOrd n → bakeGo n k imm = (n, imm)
  | Need.none, _, _, _ => rfl
  | Need.this r, k, imm, h => by
    have e : bakeTest (needFits (Need.this r)) k = bakeTest (ordFits NeedOrd.this) k := bakeTest_ord (Need.this r) k
    simp only [needToOrd, bakeNeedOrd] at h
    split at h
    · cases h
    · rename_i ht
      simp only [bakeGo, e, ht, Bool.false_eq_true, ↓reduceIte]
  | Need.pair p q, k, imm, h => by
    have e : bakeTest (needFits (Need.pair p q)) k =
        bakeTest (ordFits (NeedOrd.pair (needToOrd p) (needToOrd q))) k := bakeTest_ord (Need.pair p q) k
    simp only [needToOrd, bakeNeedOrd] at h
    split at h
    · cases h
    · rename_i ht
      unfold consOrdB at h
      split at h
      · cases h
      · rename_i hn
        injection h with h1 h2
        simp only [bakeGo, e, ht, Bool.false_eq_true, ↓reduceIte, bakeGo_fix p (So.hed k) imm h1,
          bakeGo_fix q (So.tel k) imm h2, consNeed]
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hn ⟨h1, h2⟩
  | Need.both r h t, k, imm, hf => by
    have e : bakeTest (needFits (Need.both r h t)) k =
        bakeTest (ordFits (NeedOrd.both (needToOrd h) (needToOrd t))) k := bakeTest_ord (Need.both r h t) k
    simp only [needToOrd, bakeNeedOrd] at hf
    split at hf
    · cases hf
    · rename_i ht
      generalize hc : consOrdB (bakeNeedOrd (needToOrd h) (So.hed k)) (bakeNeedOrd (needToOrd t) (So.tel k)) = c at hf
      cases c with
      | pair x y =>
        injection hf with e1 e2
        subst e1 e2
        unfold consOrdB at hc
        split at hc
        · cases hc
        · rename_i hn
          injection hc with h1 h2
          simp only [bakeGo, e, ht, Bool.false_eq_true, ↓reduceIte, bakeGo_fix h (So.hed k) imm h1,
            bakeGo_fix t (So.tel k) imm h2, consNeed]
          rw [if_neg]
          rintro ⟨rfl, rfl⟩
          exact hn ⟨h1, h2⟩
      | _ => cases hf

/-- **`+bake-need` bakes nothing at a need whose shape `+bake-need-ord` keeps.** -/
theorem bakeNeed_fix {n : Need} {k : Sock} (h : bakeNeedOrd (needToOrd n) k = needToOrd n) :
    bakeNeed n k = (n, []) :=
  bakeGo_fix n k [] h

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `Option.bind` reads its function at the value only. -/
theorem bind_congr_some {α β : Type} {o : Option α} {f g : α → Option β} (h : ∀ a, o = some a → f a = g a) :
    o.bind f = o.bind g := by
  cases o with
  | none => rfl
  | some a => exact h a rfl

/-- **The n-ary final pass reads its bake at needs of the shape `ord` only.** -/
theorem finishLFC_bake_congr (env : CallEnv) (nm : Nomm) (ord : NeedOrd) (cape : Cape)
    {bake bake' : Need → Need × List (Nat × Noun)} (h : ∀ ned, needToOrd ned = ord → bake ned = bake' ned) :
    finishLFC (S := S) (Map := Map) env nm ord cape bake = finishLFC (S := S) (Map := Map) env nm ord cape bake' := by
  unfold finishLFC
  refine bind_congr_some fun ⟨nex, g1⟩ _ => ?_
  dsimp only
  split
  · rfl
  · refine bind_congr_some fun ⟨nedF, g2⟩ h2 => ?_
    dsimp only
    rw [h nedF (needOrdAllocRegs_ord ord g1 g2 nedF h2)]

end Comp

namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- A bake of the n-ary final pass. -/
abbrev BakeFn : Type := Comp.Need → Comp.Need × List (Nat × Noun)

/-- **The bake is the identity at every need of the shape `ord`**: the final pass at `ord` bakes
nothing. -/
def BakeFix (bake : BakeFn) (ord : NeedOrd) : Prop := ∀ ned, Comp.needToOrd ned = ord → bake ned = (ned, [])

/-- `+bake-need` at a sock is the identity at a shape `+bake-need-ord` keeps. -/
theorem bakeFix_bakeNeed {k : Sock} {ord : NeedOrd} (h : Comp.bakeNeedOrd ord k = ord) :
    BakeFix (fun n => Comp.bakeNeed n k) ord := fun ned e => Comp.bakeNeed_fix (by rw [e]; exact h)

/-- **The n-ary class `G`, read at the empty bake, with every bake `B` admits.** -/
def bakeN (B : Bell → BakeFn → Prop) (G : NaryClass) : NaryClass :=
  fun env N bl cape bake nm => B bl bake ∧ G env N bl cape (fun ned => (ned, [])) nm

/-- The empty bake (the premise of every part of `FN15`). -/
def EmptyB : Bell → BakeFn → Prop := fun _ bake => ∀ ned, bake ned = (ned, [])

/-- **The bakes of the reference**: nothing, or `+bake-need` at the bell's sock (`DOf`'s bake). -/
def SockB : Bell → BakeFn → Prop := fun bl bake => EmptyB bl bake ∨ ∀ ned, bake ned = Comp.bakeNeed ned bl.less

theorem emptyB_bakeFix {bl : Bell} {bake : BakeFn} (h : EmptyB bl bake) (ord : NeedOrd) : BakeFix bake ord :=
  fun ned _ => h ned

/-- **The n-ary facts of `bakeN B G` where the bake bakes** (`¬ BakeFix bake ord`): the four
fields of `ClassLeavesH` on the n-ary side, at those straights only.  NOT PROVED for `SockB`. -/
structure BakedLeaves (S : Type) [Comp.HoonSet S] (lib : Lib) (B : Bell → BakeFn → Prop) (G : NaryClass) :
    Prop where
  rawNary : ∀ (code : Bell → Option Nomm) (bl : Bell) (nm : Nomm) (env : Comp.CallEnv) (ord : NeedOrd)
    (cape : Cape) (data : Noun) (bake : BakeFn) (s : Straight (TreapMap mugF)) (N : Needs),
    CodeOK lib code → Annot lib code (SkaModel.Fits bl.less) bl.fol nm → bl.less = Sock.mk cape data →
    Comp.CapeNorm cape → bakeN B G env N bl cape bake nm → ¬ BakeFix bake ord → Comp.CalleeNeeds env N →
    Comp.finishLFC (S := S) env nm ord cape bake = some s → BellContract lib N bl false s
  optInNary : ∀ env N bl cape bake nm ord (s : Straight (TreapMap mugF)), bakeN B G env N bl cape bake nm →
    ¬ BakeFix bake ord → Comp.finishLFC (S := S) env nm ord cape bake = some s → Opt.OptIn s.blocks
  entryNary : ∀ env N bl cape bake nm ord (s : Straight (TreapMap mugF)), bakeN B G env N bl cape bake nm →
    ¬ BakeFix bake ord → Comp.finishLFC (S := S) env nm ord cape bake = some s →
    ∀ x, SkaModel.Fits bl.less x → ∀ args, SkaModel.split s.need x = some args →
      ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace), Opt.EntryOK lib O s gul st args t
  totalNary : ∀ env N bl cape bake nm ord (c : Straight (TreapMap mugF)), bakeN B G env N bl cape bake nm →
    ¬ BakeFix bake ord → Comp.finishLFC (S := S) env nm ord cape bake = some c →
    ∃ sfuel fuel s', Opt.optimizeF fuel ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints,
      Opt.switchChains sfuel⟩ c = some s' ∧ nock (C optBody (C c.toNoun optC)) optBody = some s'.toNoun

variable {S : Type} [Comp.HoonSet S]

/-- **At the empty bake nothing bakes**: `BakedLeaves` holds with no premise. -/
theorem bakedLeaves_emptyB (lib : Lib) (G : NaryClass) : BakedLeaves S lib EmptyB G where
  rawNary := fun _ _ _ _ ord _ _ _ _ _ _ _ _ _ hf hb => (hb (emptyB_bakeFix hf.1 ord)).elim
  optInNary := fun _ _ _ _ _ _ ord _ hf hb => (hb (emptyB_bakeFix hf.1 ord)).elim
  entryNary := fun _ _ _ _ _ _ ord _ hf hb => (hb (emptyB_bakeFix hf.1 ord)).elim
  totalNary := fun _ _ _ _ _ _ ord _ hf hb => (hb (emptyB_bakeFix hf.1 ord)).elim

/-- **The class facts of `bakeN B G`**: those of `G` (at the empty bake) where the bake is the
identity at the shape, `BakedLeaves` where it bakes. -/
theorem classLeavesH_bakeN {lib : Lib} {FM : MonoClassH} {G : NaryClass} {B : Bell → BakeFn → Prop}
    (h : ClassLeavesH S lib FM G) (hB : BakedLeaves S lib B G) : ClassLeavesH S lib FM (bakeN B G) where
  rawMono := h.rawMono
  rawNary := fun code bl nm env ord cape data bake s N hok hA hbl hn hf hc hs => by
    by_cases hx : BakeFix bake ord
    · rw [Comp.finishLFC_bake_congr env nm ord cape hx] at hs
      exact h.rawNary code bl nm env ord cape data _ s N hok hA hbl hn hf.2 hc hs
    · exact hB.rawNary code bl nm env ord cape data bake s N hok hA hbl hn hf hx hc hs
  optInMono := h.optInMono
  optInNary := fun env N bl cape bake nm ord s hf hs => by
    by_cases hx : BakeFix bake ord
    · rw [Comp.finishLFC_bake_congr env nm ord cape hx] at hs
      exact h.optInNary env N bl cape _ nm ord s hf.2 hs
    · exact hB.optInNary env N bl cape bake nm ord s hf hx hs
  entryMono := h.entryMono
  entryNary := fun env N bl cape bake nm ord s hf hs => by
    by_cases hx : BakeFix bake ord
    · rw [Comp.finishLFC_bake_congr env nm ord cape hx] at hs
      exact h.entryNary env N bl cape _ nm ord s hf.2 hs
    · exact hB.entryNary env N bl cape bake nm ord s hf hx hs
  totalMono := h.totalMono
  totalNary := fun env N bl cape bake nm ord c hf hs => by
    by_cases hx : BakeFix bake ord
    · rw [Comp.finishLFC_bake_congr env nm ord cape hx] at hs
      exact h.totalNary env N bl cape _ nm ord c hf.2 hs
    · exact hB.totalNary env N bl cape bake nm ord c hf hx hs

/-- **Every member of `FN15` has the empty bake.** -/
theorem fn15_emptyB {lib : Lib} {env : Comp.CallEnv} {N : Needs} {bl : Bell} {cape : Cape} {bake : BakeFn}
    {nm : Nomm} (h : FN15 S lib env N bl cape bake nm) : EmptyB bl bake := by
  rcases h with (h | h | h) | h
  · exact h.2.2
  · exact h.2.2
  · exact h.elim
  · exact h.elim

/-- **`FN15` is the instance of `bakeN` at the empty bake.** -/
theorem bakeN_emptyB_iff {lib : Lib} {env : Comp.CallEnv} {N : Needs} {bl : Bell} {cape : Cape}
    {bake : BakeFn} {nm : Nomm} :
    bakeN EmptyB (FN15 S lib) env N bl cape bake nm ↔ FN15 S lib env N bl cape bake nm := by
  constructor
  · rintro ⟨hb, h⟩
    have e : bake = fun ned => (ned, []) := funext hb
    exact e ▸ h
  · intro h
    have hb := fn15_emptyB h
    have e : bake = fun ned => (ned, []) := funext hb
    exact ⟨hb, e ▸ h⟩

/-- **The new n-ary class**: `FN15` with the sock's bake (`DOf`'s) admitted. -/
def FN16 (S : Type) [Comp.HoonSet S] (lib : Lib) : NaryClass := bakeN SockB (FN15 S lib)

/-- `FN15 ⊆ FN16`. -/
theorem fn16_of_fn15 {lib : Lib} {env : Comp.CallEnv} {N : Needs} {bl : Bell} {cape : Cape} {bake : BakeFn}
    {nm : Nomm} (h : FN15 S lib env N bl cape bake nm) : FN16 S lib env N bl cape bake nm :=
  let h' := bakeN_emptyB_iff.mpr h
  ⟨Or.inl h'.1, h'.2⟩

/-- **The class facts of the pair `FM15`, `FN16`** from `ClassLeaves15` and the named premise
`BakedLeaves` (the n-ary facts where the sock's bake bakes). -/
theorem classLeaves16_of {lib : Lib} {HC : (Nomm → NeedOrd → Bool) → Lib → MonoClass}
    (hR : ∀ snd, RawMonoH S (TreapMap mugF) lib snd (HC snd lib)) (h : ClassLeaves15 S lib HC)
    (hB : BakedLeaves S lib SockB (FN15 S lib)) : ClassLeavesH S lib (FM15 S lib HC) (FN16 S lib) :=
  classLeavesH_bakeN (classLeaves15_of hR h) hB

/-- `classLeaves15_of` is the instance at the empty bake (no premise on the bake). -/
theorem classLeaves15_bakeN {lib : Lib} {HC : (Nomm → NeedOrd → Bool) → Lib → MonoClass}
    (hR : ∀ snd, RawMonoH S (TreapMap mugF) lib snd (HC snd lib)) (h : ClassLeaves15 S lib HC) :
    ClassLeavesH S lib (FM15 S lib HC) (bakeN EmptyB (FN15 S lib)) :=
  classLeavesH_bakeN (classLeaves15_of hR h) (bakedLeaves_emptyB lib _)

#check @Comp.bakeGo_fix
#check @Comp.bakeNeed_fix
#check @Comp.finishLFC_bake_congr
#check @BakeFix
#check @bakeFix_bakeNeed
#check @bakeN
#check @EmptyB
#check @SockB
#check @BakedLeaves
#check @bakedLeaves_emptyB
#check @classLeavesH_bakeN
#check @fn15_emptyB
#check @bakeN_emptyB_iff
#check @FN16
#check @fn16_of_fn15
#check @classLeaves16_of
#check @classLeaves15_bakeN
#print axioms classLeaves16_of
#print axioms Comp.bakeGo_fix
#print axioms classLeaves15_bakeN

end Glue
end SkaModel
end Formalization
