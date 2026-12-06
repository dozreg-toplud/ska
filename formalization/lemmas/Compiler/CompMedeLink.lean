import lemmas.Compiler.CompCopyLink
import lemmas.Compiler.CompRunStDef
import lemmas.Hoon.ListsMore

/-!
# `+crash-need`, `+mede`, `+lazy-bound` and `+proxy` of the door of `+comp`

`+crash-need` (door axis `27310`, core axis `43694`, no hint) adds to block
`o` a `%cel` of the atom (an immediate put in a fresh register, or a
register) and a zero into each register of the need but the register that
holds the atom (a `+murn` over `+flatten-need`, af5cc39): the fetch crashes
there.  It tests `(~(has by soft.gen) o)` in both branches: the link takes
the branch where `o` is not a key of `soft` (`GenRest.SoftOut`), where the
pill runs `+add-ops` as the model does, and otherwise the pill runs
`+soft-ask`, which has no model.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {ctx : Noun}

/-! ## `+crash-need` -/

-- BEGIN gen crashneed
def crnG : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 244)))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 245)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 1) (A 0x6d6d69)) (C (C (A 1) (A 0)) (C (A 0) (A 6))))))))

def crnBat : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0x17defea) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) crnG) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 116)))) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 0xfdfe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A 0x2aabe) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (C (A 0) (A 245)) (C (A 0) (A 123))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 0x2aee) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6c6563)) (C (A 0) (A 117))) (C (A 0) (A 2))))))) (C (A 0) (A 2))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 116))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 0x1fdfe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 0x1fdfe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) (C (A 0) (A 254)))) (C (A 8) (C (C (A 9) (C (A 0x2aabe) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 0x2aee) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 1003)) (C (A 0) (A 6)))) (C (A 1) (A 0))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 63)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (C (A 0) (A 14)) (C (A 0) (A 507))))) (C (A 0) (A 2)))))))))) (C (A 8) (C (C (A 9) (C (A 0x2aee) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 491)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0x6c6563)) (C (A 0) (A 2))) (C (A 0) (A 6)))))))) (C (A 0) (A 2))))))))))))))))))))))))))

def crnArm : Noun :=
  (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 0) (C (A 0x6d6d69) (A 0))) (C (A 0x656e6f6e) (A 0))))) (C (C (A 1) crnBat) (C (A 0) (A 1)))))
-- END gen crashneed


/-- `+crash-need` is at door axis `27310` (core axis `43694`). -/
theorem comp_crn_at : slot? 27310 comp.door = some crnArm := by kernel_rfl

/-- The arm `crash-need` builds its gate. -/
theorem comp_crn_arm (d : Noun) : nock d crnArm =
    some (C crnBat (C (C (A 0) (C (C (A 0) (C (A 0x6d6d69) (A 0))) (C (A 0x656e6f6e) (A 0)))) d)) := by
  unfold crnArm; simp only [nock_exec]

/-- The sample `atom=(each [%imm n=@] @uvre)` of `+crash-need`. -/
def crnAtomNoun : Sum Nat Nat → Noun
  | Sum.inl n => C (A 0) (C (A 0x6d6d69) (A n))
  | Sum.inr r => C (A 1) (A r)

/-- The fill of `+crash-need` as the model writes it: a zero into each
register of the need, but the register that holds the atom. -/
def crnFill : Sum Nat Nat → Need → List Pole
  | Sum.inr p, ned => ((flattenNeed ned).filter (· != p)).map fun y => Pole.imm (A 0) y
  | Sum.inl _, ned => (flattenNeed ned).map fun y => Pole.imm (A 0) y

/-- What the gate `crnG` of the `+murn` gives at an element `x`. -/
def crnF : Sum Nat Nat → Noun → Noun
  | Sum.inr p, x => if x = A p then A 0 else C (A 0) (C (A 0x6d6d69) (C (A 0) x))
  | Sum.inl _, x => C (A 0) (C (A 0x6d6d69) (C (A 0) x))

theorem crn_filterMap (atom : Sum Nat Nat) : ∀ l : List Nat,
    (l.map A).filterMap (fun x => unitVal (crnF atom x))
      = ((match atom with
          | Sum.inr p => l.filter (· != p)
          | Sum.inl _ => l).map fun y => Pole.imm (A 0) y).map Pole.toNoun
  | [] => by cases atom <;> rfl
  | y :: l => by
    have ih := crn_filterMap atom l
    cases atom with
    | inr p =>
      by_cases e : y = p
      · subst e; simpa [crnF, unitVal] using ih
      · simpa [crnF, unitVal, e, Pole.toNoun, Tag.imm] using ih
    | inl n => simpa [crnF, unitVal, Pole.toNoun, Tag.imm] using ih

/-- The arm `+murn` builds its gate. -/
theorem crn_murn_arm (c : Noun) :
    nock c murn.arm = some (C murn.battery (C (C (A 0) buntGate) c)) := by
  nock_open murn.arm; simp only [nock_exec]; rfl

/-- The `+murn` of `+crash-need`: a zero into each register but the atom's,
on every context of the gate whose sample is `[o atom ned]`. -/
theorem crn_fill (atom : Sum Nat Nat) (ned : Need) (B o rest : Noun) :
    nock (C murn.battery (C (C (listNoun A (flattenNeed ned))
        (C crnG (C (A 0) (C B (C (C o (C (crnAtomNoun atom) ned.toNoun)) rest))))) layer2))
      murn.battery = some (listNoun Pole.toNoun (crnFill atom ned)) := by
  rw [cd_listNoun_listN, cd_listNoun_listN,
    murn_gate layer2 homoIn_layer2 crnG (A 0) _ (crnF atom) _ (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      cases atom with
      | inr p =>
        by_cases e : y = p
        · subst e; simp [nock_exec, crnG, crnF, crnAtomNoun]
        · have e' : A y ≠ A p := fun h => e (by cases h; rfl)
          simp [nock_exec, crnG, crnF, crnAtomNoun, e']
      | inl n => simp [nock_exec, crnG, crnF, crnAtomNoun]),
    crn_filterMap]
  cases atom <;> rfl

/-- `+has:by` on `soft` at a key it lacks. -/
theorem crn_has (x : GenRest) (o : Nat) (hs : x.SoftOut o) :
    nock (C by.has.battery (C (A o) (C by.battery (C x.soft layer2)))) by.has.battery
      = some (A 1) := by
  rw [has_gate layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ (A o) x.soft (A 0) hs]
  rfl

/-- **What the gate of `+kern` reads of `soft.gen` at a block `oLaz`**, from the rest `x`: the
test `(~(has by soft.gen) o-laz)` (`sf`) and, where it is yes, the product `K` of the gate of
`+soft-ask` (the arm by its Hoon path) on `[o-laz src ned]`, and (track L1) where it is yes, the
entry `+got:by` finds, whose `head` (axis `254`, `softHeadN`) is an atom: `+crash-need` puts an
immediate there.  `KernSoft.out` is the instance where the block is not a key (the old hypothesis
`x.SoftOut oLaz`); the instance at the noun of a model soft map is `kernSoft_S`
(`CompKernSoft.lean`). -/
structure KernSoft (ctx : Noun) (x : GenRest) (oLaz : Nat) where
  sf : Bool
  K : Nat → Need → Gen (TreapMap mugF) → Option Noun
  has : nock (C by.has.battery (C (A oLaz) (C by.battery (C x.soft layer2)))) by.has.battery
    = some (if sf then A 0 else A 1)
  got : sf = true → ∃ c h, getF mugF (A oLaz) x.soft = some (C (A 0) c) ∧ slot? 254 c = some (A h)
  ask : sf = true → ∃ ARM SB BUNT, slot? armtab.«s6/comp/$/soft-ask».bax comp.door = some ARM ∧
    (∀ d, nock d ARM = some (C SB (C BUNT d))) ∧
    ∀ src (ned : Need) g, nock (C SB (C (C (A oLaz) (C (A src) ned.toNoun)) (compCore g x ctx))) SB = K src ned g

/-- The block is not a key of `soft`: the test is no, `+soft-ask` is not called. -/
def KernSoft.out {x : GenRest} {oLaz : Nat} (hs : x.SoftOut oLaz) : KernSoft ctx x oLaz :=
  ⟨false, fun _ _ _ => none, crn_has x oLaz hs, (fun h => by cases h), (fun h => by cases h)⟩

/-- `head:(~(got by soft.gen) o)` read off the noun `soft` (`+crash-need`, line 5989): the atom at
axis `254` (`head`, the seventh field of a `soft-call`) of the entry `+got:by` finds; `none` where
there is no entry or no such atom. -/
noncomputable def softHeadN (soft : Noun) (o : Nat) : Option Nat :=
  match getF mugF (A o) soft with
  | some (Noun.cell (Noun.atom 0) c) => (match slot? 254 c with
    | some (Noun.atom h) => some h
    | _ => none)
  | _ => none

/-- **`+crash-need` as a function to the noun of the state** (Hoon lines 5967 to 5994): at a soft
block (`sf`) the product `K` of `+soft-ask`, for an immediate after `+re` and `[%imm n r]` added
to the HEAD block of the soft call (`softHeadN`, track L1); elsewhere the model's `crashNeed`. -/
noncomputable def crashNeedN (x : GenRest) (sf : Bool) (K : Nat → Need → Gen (TreapMap mugF) → Option Noun)
    (o : Nat) (atom : Sum Nat Nat) (ned : Need) (g : Gen (TreapMap mugF)) : Option Noun :=
  if sf then (match atom with
    | Sum.inr p => K p ned g
    | Sum.inl n => (softHeadN x.soft o).bind fun h =>
        (addOps h [Pole.imm (A n) g.re] { g with re := g.re + 1 }).bind fun u => K g.re ned u.2)
  else (crashNeed o atom ned g).map fun p => genNoun p.2 x

/-- Where the block is not soft it is the model's `crashNeed`. -/
theorem crashNeedN_out (x : GenRest) (K : Nat → Need → Gen (TreapMap mugF) → Option Noun) (o : Nat)
    (atom : Sum Nat Nat) (ned : Need) (g : Gen (TreapMap mugF)) :
    crashNeedN x false K o atom ned g = (crashNeed o atom ned g).map fun p => genNoun p.2 x := rfl

/-- **`+crash-need`** at any answer of `soft.gen` (`KernSoft`; the old hypothesis "`o` is not a
key of `soft`" is `KernSoft.out`): at a soft block `+soft-ask`, elsewhere the model's ops added
to block `o` (`got` crashes on a missing block, where the model is `none`). -/
theorem comp_crash_need (hc : CompIn ctx) (x : GenRest) (g : Gen (TreapMap mugF)) (o : Nat)
    (atom : Sum Nat Nat) (ned : Need) (ks : KernSoft ctx x o) :
    nock (C crnBat (C (C (A o) (C (crnAtomNoun atom) ned.toNoun)) (compCore g x ctx))) crnBat
      = crashNeedN x ks.sf ks.K o atom ned g := by
  have hfn := comp_flatten_need hc (genNoun g x) ned
  have hD1 := comp_fn_at
  have hD2 := comp_add_ops_at
  have hD3 := comp_re_at
  cases hsf : ks.sf
  case true =>
    obtain ⟨ARM, SB, BUNT, hD5, harm, hK⟩ := ks.ask hsf
    have hhas := ks.has
    rw [hsf] at hhas
    simp only [if_true] at hhas
    cases atom with
    | inr r =>
      have hfill := crn_fill (Sum.inr r) ned
      simp only [crnAtomNoun] at hfill
      have hK' := hK r ned g
      simp only [compCore] at hfn hK' ⊢
      unfold crnBat
      generalize comp.door = Dr at hD1 hD2 hD3 hD5 hfn hK' ⊢
      simp [nock_exec, crnAtomNoun, hD1, comp_fn_arm, hfn, hc, crn_murn_arm, murn.arm_at, hfill, by_arm,
        by.arm_at, by.has.arm_at, has_arm, hhas, hD5, harm, hK', crashNeedN]
    | inl n =>
      have hfill := crn_fill (Sum.inl n) ned
      simp only [crnAtomNoun, crnFill] at hfill
      have hre := comp_re' ctx x g
      obtain ⟨c, h, hget, hsl⟩ := ks.got hsf
      have hgot := got_gate layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ (A o) x.soft c hget
      have hhd : softHeadN x.soft o = some h := by simp [softHeadN, hget, hsl]
      have hao := comp_add_ops x hc { g with re := g.re + 1 } h [Pole.imm (A n) g.re]
      simp only [listNoun, Pole.toNoun, Tag.imm] at hao
      cases ea : addOps h [Pole.imm (A n) g.re] { g with re := g.re + 1 } with
      | none =>
        rw [ea] at hao
        simp only [compCore] at hfn hao ⊢
        unfold crnBat
        generalize comp.door = Dr at hD1 hD2 hD3 hD5 hfn hao hre ⊢
        simp [nock_exec, crnAtomNoun, hD1, comp_fn_arm, hfn, hc, crn_murn_arm, murn.arm_at, hfill, by_arm,
          by.arm_at, by.has.arm_at, has_arm, hhas, hD2, comp_add_ops_arm, hao, crashNeedN, ea, hD3, hre,
          by.got.arm_at, got_arm, hgot, hsl, hhd]
      | some u =>
        obtain ⟨u0, g2⟩ := u
        rw [ea] at hao
        have hK' := hK g.re ned g2
        simp only [compCore, Option.map_some] at hfn hao hK' ⊢
        unfold crnBat
        generalize comp.door = Dr at hD1 hD2 hD3 hD5 hfn hao hre hK' ⊢
        simp [nock_exec, crnAtomNoun, hD1, comp_fn_arm, hfn, hc, crn_murn_arm, murn.arm_at, hfill, by_arm,
          by.arm_at, by.has.arm_at, has_arm, hhas, hD2, comp_add_ops_arm, hao, crashNeedN, ea, hD3, hre,
          hD5, harm, hK', by.got.arm_at, got_arm, hgot, hsl, hhd]
  have hhas := ks.has
  rw [hsf] at hhas
  simp only [Bool.false_eq_true, if_false] at hhas
  rw [crashNeedN_out]
  cases atom with
  | inr r =>
    have hfill := crn_fill (Sum.inr r) ned
    simp only [crnAtomNoun] at hfill
    have hao := comp_add_ops x hc g o (Pole.cel r :: crnFill (Sum.inr r) ned)
    simp only [listNoun, Pole.toNoun, Tag.cel] at hao
    have hcn : crashNeed (Map := TreapMap mugF) o (Sum.inr r) ned
        = addOps o (Pole.cel r :: crnFill (Sum.inr r) ned) := rfl
    simp only [compCore] at hfn hao ⊢
    unfold crnBat
    generalize comp.door = Dr at hD1 hD2 hD3 hfn hao ⊢
    simp [nock_exec, crnAtomNoun, hD1, comp_fn_arm, hfn, hc, crn_murn_arm, murn.arm_at, hfill, by_arm,
      by.arm_at, by.has.arm_at, has_arm, hhas, hD2, comp_add_ops_arm, hao, hcn]
  | inl n =>
    have hfill := crn_fill (Sum.inl n) ned
    simp only [crnAtomNoun, crnFill] at hfill
    have hre := comp_re' ctx x g
    have hao := comp_add_ops x hc { g with re := g.re + 1 } o
      (Pole.imm (A n) g.re :: Pole.cel g.re :: (flattenNeed ned).map fun y => Pole.imm (A 0) y)
    simp only [listNoun, Pole.toNoun, Tag.cel, Tag.imm] at hao
    simp only [compCore] at hfn hao ⊢
    unfold crnBat
    generalize comp.door = Dr at hD1 hD2 hD3 hfn hao hre ⊢
    simp [nock_exec, crnAtomNoun, hD1, comp_fn_arm, hfn, hc, crn_murn_arm, murn.arm_at, hfill, by_arm,
      by.arm_at, by.has.arm_at, has_arm, hhas, hD2, comp_add_ops_arm, hao, crashNeed, listNoun, Pole.toNoun, hD3, hre, re, bind, StateT.bind]

/-! ## `+walk-lazy` on `[sure ~ ~]`

`+walk-lazy` (door axis `30`, core axis `46`) slams its gate `f` on `[o
sure.laz gen]`, puts the product in `gen`, and on `fork.laz = ~`,
`bond.laz = ~` returns it.  The model `walkLazy` of `Ska/CompLazyArms.lean`
does the same (`f o s`, then `pure ()`), and `mede` of `Ska/CompModel.lean`
inlines that single call.
-/

def mdLoop : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 12)))) (C (C (A 0) (A 1022)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 9) (C (A 0x2aee) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 1018)) (C (A 0) (A 13)))) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1018))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 0xaaae) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (C (A 1) (A 0x6d6d69)) (C (A 0) (A 1018)))))) (C (A 0) (A 14))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 9) (C (A 2) (C (A 10) (C (C (A 1018) (C (A 0) (A 2036))) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 1018) (C (A 0) (A 2037))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1))))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 12))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1018))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 0xaaae) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (C (A 1) (A 0x6d6d69)) (C (A 0) (A 1018)))))) (C (A 0) (A 14))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 9) (C (A 0x2aee) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 1018)) (C (A 0) (A 26)))) (C (A 1) (A 0))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 9) (C (A 2) (C (A 10) (C (C (A 1018) (C (A 0) (A 2036))) (C (A 10) (C (C (A 6) (C (A 0) (A 54))) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 1018) (C (A 0) (A 2037))) (C (A 10) (C (C (A 6) (C (A 0) (A 55))) (C (A 0) (A 1))))))))))))))))))))))))))

def mdGate : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1399) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 1) mdLoop) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))))

def mdBat : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x706f68)))) (C (A 0) (A 28)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 9) (C (A 1398) (C (A 0) (A 15)))) (C (C (C (A 0) (A 2)) (C (A 0) (A 62))) (C (C (A 0) (A 2)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 123)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 1) (A 0)) (C (C (A 7) (C (C (A 9) (C (A 4) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 62)))) (C (C (A 1) mdGate) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))))))))))

def mdArm : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (C (A 0) (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))))) (C (C (A 1) mdBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6564656d2d706d6f63) (C (C (A 0) (A 0x7ffff)) (A 0))))) (C (A 0) (A 1))))))

def wlBat : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 0) (A 27)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 116)) (C (A 0) (A 62))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 106)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 107)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 234)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 9) (C (A 191) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 9) (C (A 191) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 0) (A 30))) (C (C (A 1) (C (A 7) (C (C (A 10) (C (C (A 13) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 13))) (C (A 10) (C (C (A 26) (C (A 0) (A 49))) (C (A 10) (C (C (A 12) (C (A 0) (A 48))) (C (A 0) (A 7))))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 13))) (C (A 10) (C (C (A 26) (C (A 0) (A 51))) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 7))))))))))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 235)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 9) (C (A 191) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (C (A 0) (A 30))) (C (C (A 1) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 13))) (C (A 10) (C (C (A 26) (C (A 0) (A 25))) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0) (A 7))))))))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))))))))))))

def wlArm : Noun :=
  (C (A 7) (C (C (A 8) (C (C (C (A 1) (A 0)) (C (C (A 7) (C (C (A 9) (C (A 191) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 7) (C (C (C (C (A 1) (A 0)) (C (C (A 7) (C (C (A 9) (C (A 4) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 6)))) (C (A 0) (A 6))) (C (A 8) (C (C (A 0) (A 2)) (C (C (A 1) (C (A 0) (A 15))) (C (A 0) (A 1))))))))) (C (C (A 1) wlBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x797a616c2d6b6c61772d706d6f63) (C (C (A 0) (A 0x7ffff)) (A 0))))) (C (A 0) (A 1))))))


/-- `+walk-lazy` is at door axis `30` (core axis `46`). -/
theorem comp_wl_at : slot? 30 comp.door = some wlArm := by kernel_rfl

/-- `+mede` is at door axis `27307` (core axis `43691`). -/
theorem comp_md_at : slot? 27307 comp.door = some mdArm := by kernel_rfl

/-- `+walk-lazy` on `[s ~ ~]` is one slam of its gate `[Fb [Fs Fc]]` (on
every door `D`: the arm reads none of it). -/
theorem comp_walk_lazy (D Fb Fs Fc G : Noun) (o : Nat) (s : Sure CSet) (out : Option Noun)
    (hf : nock (C Fb (C (C (A o) (C s.toNoun G)) Fc)) Fb = out) :
    nock (C wlBat (C (C (A o) (C (lazyNoun s) (C Fb (C Fs Fc)))) (C D (C G ctx)))) wlBat
      = out := by
  unfold wlBat
  cases out with
  | none => simp [nock_exec, lazyNoun, hf]
  | some R => simp [nock_exec, lazyNoun, hf]

/-! ## The loop of `+mede` -/

/-- The subject of the loop of the gate of `+mede`: the need, the gate with
its sample `[o' sur gen-init]`, and the context of the gate (`o` and the
gate of `+mede` with `som` in its sample). -/
def mdT (x : GenRest) (ctx SUR GI B TH LAZ : Noun) (o o' : Nat) (ned : Need) (som : Noun)
    (g : Gen (TreapMap mugF)) : Noun :=
  C mdLoop (C ned.toNoun (C mdGate (C (C (A o') (C SUR GI)) (C (A o) (C B (C (C TH (C som LAZ))
    (C comp.door (C (genNoun g x) ctx))))))))

/-- **The constant fits the need**: no `+crash-need` in `+mede`'s loop (a cell wherever the need
is `^` or `%both`). -/
def MedeFits : Noun → Need → Prop
  | Noun.cell a b, Need.pair p q => MedeFits a p ∧ MedeFits b q
  | Noun.cell a b, Need.both _ h t => MedeFits a h ∧ MedeFits b t
  | Noun.atom _, Need.pair _ _ => False
  | Noun.atom _, Need.both _ _ _ => False
  | _, _ => True

/-- **The loop of `+mede` on the state `M`** (Hoon `+mede`, the loop of its gate), with the model
`cr` of `+crash-need` on an immediate: `medeLoop` at `MT` with `crashNeed` (`medeLoopM_T`),
`medeLoopS` at `MS` with `crashNeedS` (`medeLoopM_S`, `CompKernSoft.lean`). -/
def medeLoopM (M : RunSt) (cr : Nat → Need → M.M Unit) (o : Nat) : Noun → Need → M.M Unit
  | _, Need.none => pure ()
  | som, Need.this r => M.lift (addOps o [Pole.imm som r])
  | Noun.atom n, Need.pair p q => cr n (Need.pair p q)
  | Noun.cell a b, Need.pair p q => do medeLoopM M cr o a p; medeLoopM M cr o b q
  | Noun.atom n, Need.both r h t => cr n (Need.both r h t)
  | Noun.cell a b, Need.both r h t => do
      M.lift (addOps o [Pole.imm (C a b) r])
      medeLoopM M cr o a h
      medeLoopM M cr o b t

theorem medeLoopM_T (o : Nat) : ∀ (ned : Need) (som : Noun),
    medeLoopM MT (fun n ned => crashNeed o (Sum.inl n) ned) o som ned = medeLoop o som ned := by
  intro ned
  induction ned with
  | none => intro som; simp only [medeLoopM, medeLoop]
  | this r => intro som; simp only [medeLoopM, medeLoop, lift_T]
  | pair p q ihp ihq => intro som; cases som <;> simp only [medeLoopM, medeLoop, ihp, ihq]
  | both r h t ihh iht => intro som; cases som <;> simp only [medeLoopM, medeLoop, ihh, iht, lift_T]

/-- `+crash-need` of an immediate where the block is not a key of `soft`, in the form the loop of
`+mede` asks at `MT`. -/
theorem crn_T (hc : CompIn ctx) (x : GenRest) (o : Nat) (hs : x.SoftOut o) (g : Gen (TreapMap mugF)) (n : Nat)
    (ned : Need) :
    nock (C crnBat (C (C (A o) (C (crnAtomNoun (Sum.inl n)) ned.toNoun)) (compCore g x ctx))) crnBat
      = (crashNeed o (Sum.inl n) ned g).map fun p => genNoun p.2 x :=
  (comp_crash_need hc x g o (Sum.inl n) ned (KernSoft.out hs)).trans (crashNeedN_out _ _ _ _ _ _)

/-- **The loop of `+mede`** on any state `M` (track K19; it was on the `Gen` at a block that is
not a key of `soft`): `medeLoopM` with the model `cr` of `+crash-need`, whose link `hcn` is asked
under `Q` only, at a call where `Q` holds or the constant fits the need (`MedeFits`: no
`+crash-need` is reached).  At `MT` `Q` is `x.SoftOut o'`; at `MS` it is `True`. -/
theorem md_loop (M : RunSt) (hc : CompIn ctx) (x : GenRest) (SUR GI B TH LAZ : Noun) (o o' : Nat)
    (cr : Nat → Need → M.M Unit) (Q : Prop)
    (hcn : Q → ∀ (s : M.σ) (n : Nat) (ned : Need),
      nock (C crnBat (C (C (A o') (C (crnAtomNoun (Sum.inl n)) ned.toNoun)) (compCore (M.g s) (M.out s x) ctx))) crnBat
        = (cr n ned s).map fun p => genNoun (M.g p.2) (M.out p.2 x)) :
    ∀ (ned : Need) (som : Noun) (s : M.σ), (Q ∨ MedeFits som ned) →
    nock (mdT (M.out s x) ctx SUR GI B TH LAZ o o' ned som (M.g s)) mdLoop
      = (medeLoopM M cr o' som ned s).map fun p => genNoun (M.g p.2) (M.out p.2 x) := by
  have hD2 := comp_add_ops_at
  have hD4 := comp_crn_at
  intro ned
  induction ned with
  | none =>
    intro som s hs
    nock_open mdLoop
    simp [nock_exec, mdT, Need.toNoun, Tag.none, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, pure, StateT.pure]
  | this r =>
    intro som s hs
    have hao := comp_add_ops (M.out s x) hc (M.g s) o' [Pole.imm som r]
    simp only [listNoun, Pole.toNoun, Tag.imm] at hao
    simp only [compCore] at hao
    unfold mdT
    nock_open mdLoop
    generalize comp.door = Dr at hD2 hD4 hao ⊢
    simp [nock_exec, Need.toNoun, Tag.none, Tag.this, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, hD2, comp_add_ops_arm, hao]
  | pair p q ihp ihq =>
    intro som s hs
    obtain ⟨u, v, hp⟩ := cd_need_cell p
    cases som with
    | atom n =>
      have hcr := hcn (hs.resolve_right (by simp [MedeFits])) s n (Need.pair p q)
      simp only [compCore, crnAtomNoun, Need.toNoun, hp] at hcr
      unfold mdT
      nock_open mdLoop
      generalize comp.door = Dr at hD2 hD4 hcr ⊢
      simp [nock_exec, Need.toNoun, hp, Tag.none, Tag.this, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, hD4, comp_crn_arm, hcr]
    | cell a b =>
      have h1 := ihp a s (hs.imp id fun h => by simp only [MedeFits] at h; exact h.1)
      simp only [mdT, Need.toNoun, hp] at h1
      cases e1 : medeLoopM M cr o' a p s with
      | none =>
        rw [e1] at h1
        nock_open mdLoop
        simp [nock_exec, mdT, Need.toNoun, hp, Tag.none, Tag.this, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, h1, e1, bind,
          StateT.bind]
      | some r1 =>
        obtain ⟨u1, s1⟩ := r1
        rw [e1] at h1
        have h2 := ihq b s1 (hs.imp id fun h => by simp only [MedeFits] at h; exact h.2)
        simp only [mdT, Need.toNoun] at h2
        nock_open mdLoop
        simp [nock_exec, mdT, Need.toNoun, hp, Tag.none, Tag.this, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, h1, e1, h2, bind,
          StateT.bind]
  | both r h t ihh iht =>
    intro som s hs
    cases som with
    | atom n =>
      have hcr := hcn (hs.resolve_right (by simp [MedeFits])) s n (Need.both r h t)
      simp only [compCore, crnAtomNoun, Need.toNoun, Tag.both] at hcr
      unfold mdT
      nock_open mdLoop
      generalize comp.door = Dr at hD2 hD4 hcr ⊢
      simp [nock_exec, Need.toNoun, Tag.none, Tag.this, Tag.both, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, hD4, comp_crn_arm,
        hcr]
    | cell a b =>
      have hao := comp_add_ops (M.out s x) hc (M.g s) o' [Pole.imm (C a b) r]
      simp only [listNoun, Pole.toNoun, Tag.imm] at hao
      simp only [compCore] at hao
      cases e0 : addOps (Map := TreapMap mugF) o' [Pole.imm (C a b) r] (M.g s) with
      | none =>
        rw [e0] at hao
        unfold mdT
        nock_open mdLoop
        generalize comp.door = Dr at hD2 hD4 hao ⊢
        simp [nock_exec, Need.toNoun, Tag.none, Tag.this, Tag.both, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, hD2, comp_add_ops_arm,
          hao, e0, bind, StateT.bind]
      | some r0 =>
        obtain ⟨u0, g0⟩ := r0
        rw [e0] at hao
        have h1 := ihh a (M.up s g0) (hs.imp id fun h => by simp only [MedeFits] at h; exact h.1)
        simp only [mdT, M.g_up, M.out_up] at h1
        cases e1 : medeLoopM M cr o' a h (M.up s g0) with
        | none =>
          rw [e1] at h1
          unfold mdT
          nock_open mdLoop
          generalize comp.door = Dr at hD2 hD4 hao h1 ⊢
          simp [nock_exec, Need.toNoun, Tag.none, Tag.this, Tag.both, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, hD2, comp_add_ops_arm,
            hao, e0, h1, e1, bind, StateT.bind]
        | some r1 =>
          obtain ⟨u1, s1⟩ := r1
          rw [e1] at h1
          have h2 := iht b s1 (hs.imp id fun h => by simp only [MedeFits] at h; exact h.2)
          simp only [mdT] at h2
          unfold mdT
          nock_open mdLoop
          generalize comp.door = Dr at hD2 hD4 hao h1 h2 ⊢
          simp [nock_exec, Need.toNoun, Tag.none, Tag.this, Tag.both, medeLoopM, RunSt.lift_apply, M.g_up, M.out_up, Option.map_map, Function.comp_def, hD2, comp_add_ops_arm,
            hao, e0, h1, e1, h2, bind, StateT.bind]

/-- The arm `sure-require-look` builds its gate. -/
theorem comp_srl_arm (d : Noun) : nock d srlArm =
    some (C srlBat (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) d)) := by
  unfold srlArm; simp only [nock_exec]

/-- The gate of `+mede` on any state `M`: `gen` set to `gen-init`, `+sure-require-look` of `sur`,
then the loop on its need (`md_loop`). -/
theorem md_gate (M : RunSt) (hc : CompIn ctx) (hl : CompLib ctx) (x : GenRest) (G0 B TH LAZ : Noun)
    (o o' : Nat) (som : Noun) (sur : Sure CSet) (s : M.σ) (cr : Nat → Need → M.M Unit) (Q : Prop)
    (hcn : Q → ∀ (s : M.σ) (n : Nat) (ned : Need),
      nock (C crnBat (C (C (A o') (C (crnAtomNoun (Sum.inl n)) ned.toNoun)) (compCore (M.g s) (M.out s x) ctx))) crnBat
        = (cr n ned s).map fun p => genNoun (M.g p.2) (M.out p.2 x))
    (hs : ∀ ned g1, sureRequireLook sur (M.g s) = some (ned, g1) → Q ∨ MedeFits som ned)
    (h0 : ∀ y ∈ HoonSet.toList sur.lok, y ≠ 0) :
    nock (C mdGate (C (C (A o') (C sur.toNoun (genNoun (M.g s) (M.out s x))))
      (C (A o) (C B (C (C TH (C som LAZ)) (C comp.door (C G0 ctx))))))) mdGate
      = ((do let ned ← M.lift (sureRequireLook sur); medeLoopM M cr o' som ned : M.M Unit) s).map
        fun p => genNoun (M.g p.2) (M.out p.2 x) := by
  have hsrl := comp_sure_require_look (x := M.out s x) hc hl (M.g s) sur h0
  have hD := comp_srl_at
  simp only [compCore] at hsrl
  cases e : sureRequireLook sur (M.g s) with
  | none =>
    rw [e] at hsrl
    nock_open mdGate
    generalize comp.door = Dr at hD hsrl ⊢
    simp [nock_exec, hD, comp_srl_arm, hsrl, e, bind, StateT.bind, RunSt.lift_apply]
  | some p =>
    obtain ⟨ned, g1⟩ := p
    rw [e] at hsrl
    have hlp := md_loop M hc x sur.toNoun (genNoun (M.g s) (M.out s x)) B TH LAZ o o' cr Q hcn ned som (M.up s g1)
      (hs ned g1 e)
    unfold mdT at hlp
    simp only [M.g_up, M.out_up] at hlp
    nock_open mdGate
    generalize comp.door = Dr at hD hsrl hlp ⊢
    simp [nock_exec, hD, comp_srl_arm, hsrl, e, hlp, bind, StateT.bind, RunSt.lift_apply]

/-! ## `+mede`

The arm `+walk-lazy` and the gate of `+mede` start from bunts that the pill
computes by running two molds of the core at axis `15` of `ctx` (the types
of the library): `need-lazy` (arm `191`) and `sure` (arm `4`).  The
strict executor needs these runs to return (`CompMolds`); their values are
replaced by the samples before they are read.
-/

/-- The mold at arm `k` of the core at axis `15` of `ctx` returns its bunt. -/
def CompMold (ctx : Noun) (k : Nat) : Prop :=
  ∃ Q a M m v, slot? 15 ctx = some Q ∧ slot? k Q = some a ∧ nock Q a = some M ∧
    slot? 2 M = some m ∧ nock M m = some v

/-- The molds `need-lazy` and `sure` that `+walk-lazy` and `+mede` bunt. -/
def CompMolds (ctx : Noun) : Prop := CompMold ctx 191 ∧ CompMold ctx 4

/-- The arm `walk-lazy` builds its gate, given the molds. -/
theorem comp_wl_arm (hm : CompMolds ctx) (D G : Noun) :
    ∃ bunt, nock (C D (C G ctx)) wlArm = some (C wlBat (C bunt (C D (C G ctx)))) := by
  obtain ⟨⟨Q, a1, M1, m1, v1, hQ, ha1, hM1, hm1, hv1⟩, ⟨Q', a2, M2, m2, v2, hQ', ha2, hM2, hm2, hv2⟩⟩ := hm
  rw [hQ] at hQ'
  cases hQ'
  unfold wlArm
  simp [nock_exec, hQ, ha1, hM1, hm1, hv1, ha2, hM2, hm2, hv2]

/-- `+mede` on a fork-free lazy need, where the new block is not a key of
`soft` and no looked-at axis is `0`. -/
theorem comp_mede (hc : CompIn ctx) (hl : CompLib ctx) (hm : CompMolds ctx) (x : GenRest)
    (g : Gen (TreapMap mugF)) (th : Jmp) (som : Noun) (laz : Sure CSet) (hs : x.SoftOut g.bo)
    (h0 : ∀ y ∈ HoonSet.toList laz.lok, y ≠ 0) :
    nock (C mdBat (C (C th.toNoun (C som (lazyNoun laz))) (compCore g x ctx))) mdBat
      = (mede th som laz g).map fun p => C (A p.1) (genNoun p.2 x) := by
  have hm' := hm
  obtain ⟨_, ⟨Q, a2, M2, m2, v2, hQ, ha2, hM2, hm2, hv2⟩⟩ := hm'
  have he := cf_emit (x := x) hc g ⟨[], [], Termin.hop th⟩
  simp only [Blob.toNoun, listNoun, Termin.toNoun, Tag.hop] at he
  have hd : (cfEmitG ⟨[], [], Termin.hop th⟩ g).drop = g.drop := by unfold cfEmitG; split <;> rfl
  obtain ⟨bunt, hwa⟩ := comp_wl_arm hm comp.door (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ g) x)
  have hgate := md_gate MT hc hl x (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ g) x) mdBat th.toNoun
    (lazyNoun laz) g.bo g.bo som laz (cfEmitG ⟨[], [], Termin.hop th⟩ g)
    (fun n ned => crashNeed g.bo (Sum.inl n) ned) (x.SoftOut g.bo) (fun hs s n ned => crn_T hc x g.bo hs s n ned)
    (fun _ _ _ => Or.inl hs) h0
  rw [lift_T] at hgate
  simp only [medeLoopM_T] at hgate
  have hD1 := comp_drop_at
  have hD2 := comp_emit_at
  have hD3 := comp_wl_at
  simp only [compCore] at hwa ⊢
  generalize comp.door = Dr at hD1 hD2 hD3 he hwa hgate ⊢
  cases hdr : g.drop
  · have hwl := fun out h => comp_walk_lazy (ctx := ctx) Dr mdGate
      (C (A 0) (C v2 (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ g) x)))
      (C (A g.bo) (C mdBat (C (C th.toNoun (C som (lazyNoun laz)))
        (C Dr (C (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ g) x) ctx)))))
      (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ g) x) g.bo laz out h
    cases e1 : sureRequireLook laz (cfEmitG ⟨[], [], Termin.hop th⟩ g) with
    | none =>
      simp only [bind, StateT.bind, e1, Option.bind_none, Option.map_none] at hgate
      have hw := hwl none hgate
      nock_open mdBat
      simp [nock_exec, hD1, hD2, hD3, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, hwa, hw, hQ,
        ha2, hM2, hm2, hv2, e1, mede, cf_emit_g, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure]
    | some p =>
      obtain ⟨ned, g2⟩ := p
      cases e2 : medeLoop g.bo som ned g2 with
      | none =>
        simp only [bind, StateT.bind, e1, e2, Option.bind_some, Option.bind_none,
          Option.map_none] at hgate
        have hw := hwl none hgate
        nock_open mdBat
        simp [nock_exec, hD1, hD2, hD3, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, hwa, hw, hQ,
          ha2, hM2, hm2, hv2, e1, e2, mede, cf_emit_g, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure]
      | some q =>
        obtain ⟨u, g3⟩ := q
        simp only [bind, StateT.bind, e1, e2, Option.bind_some, Option.map_some] at hgate
        have hw := hwl _ hgate
        nock_open mdBat
        simp [nock_exec, hD1, hD2, hD3, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, hwa, hw, hQ,
          ha2, hM2, hm2, hv2, e1, e2, mede, cf_emit_g, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure]
  · nock_open mdBat
    simp [nock_exec, hD1, hD2, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, mede, cf_emit_g,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure]

/-! ## `+proxy` and `+lazy-bound` -/

def pxBat : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 9) (C (A 1398) (C (A 0) (A 15)))) (C (C (C (A 0) (A 2)) (C (A 0) (A 62))) (C (C (A 0) (A 2)) (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3f7e))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 8126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 62))))))))))))))))

def pxArm : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) pxBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x79786f72702d706d6f63) (C (C (A 0) (A 0x7ffff)) (A 0))))) (C (A 0) (A 1))))))

def lbBat : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x706f68)))) (C (A 0) (A 115)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 8) (C (C (A 9) (C (A 0x555de) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 61)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 230)))) (C (C (C (A 1) (A 0x7478656e)) (C (C (C (A 1) (C (C (A 0x656e6f6e) (A 0)) (A 0))) (C (C (A 1) (A 0)) (C (C (C (A 0) (A 2)) (C (A 0) (A 114))) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 0) (A 2))))) (C (A 0) (A 0))))) (C (A 0) (A 62)))))))))))))

def lbArm : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 0x7478656e) (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (A 0))) (C (C (A 1) lbBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x646e756f622d797a616c2d706d6f63) (C (C (A 0) (A 0x7ffff)) (A 0))))) (C (A 0) (A 1))))))



/-- `+proxy` is at door axis `441178`. -/
theorem comp_px_at : slot? 441178 comp.door = some pxArm := by kernel_rfl

/-- `+lazy-bound` is at door axis `884726`. -/
theorem comp_lb_at : slot? 884726 comp.door = some lbArm := by kernel_rfl

/-- `+proxy`: a fresh register, and unless dropping, `cond` takes it to `r`
and the region of block `o` (`got`: a crash where `o` has no tag, where the
model is `none`). -/
theorem comp_proxy (hc : CompIn ctx) (x : GenRest) (g : Gen (TreapMap mugF)) (r o : Nat) :
    nock (C pxBat (C (C (A r) (A o)) (compCore g x ctx))) pxBat
      = (proxy r o g).map fun p => C (A p.1) (genNoun p.2 x) := by
  have hget := getF_hoonMap (listNoun A) g.tags o
  have hgc : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  have hD := comp_re_at
  have hD1 := comp_drop_at
  have hre := comp_re' ctx x g
  simp only [genNoun] at hre
  simp only [compCore]
  generalize comp.door = Dr at hD hD1 hre ⊢
  nock_open pxBat
  cases h : g.drop
  · simp only [h, cgModeNoun, Bool.false_eq_true, ↓reduceIte] at hre
    cases e : HoonMap.get g.tags o with
    | none =>
      rw [e] at hget
      have hgot := got_gate_nil layer2 hgc (A o) _ hget
      simp [nock_exec, genNoun, cgModeNoun, h, hD, hD1, hre, dropArm, comp_h110, eqCode_atom, hc, by_arm, by.arm_at,
        by.got.arm_at, got_arm, hgot, proxy, e]
    | some tag =>
      rw [e] at hget
      have hgot := got_gate layer2 hgc (A o) _ _ hget
      have hput := put_gate layer2 gorIn_morIn_layer2 (A g.re) (condValNoun (r, tag)) _ _
        (putF_hoonMap condValNoun g.cond g.re (r, tag))
      simp only [condValNoun] at hput
      simp [nock_exec, genNoun, cgModeNoun, h, hD, hD1, hre, dropArm, comp_h110, eqCode_atom, hc, by_arm, by.arm_at,
        by.got.arm_at, got_arm, hgot, by.put.arm_at, put_arm, hput, proxy, e]
  · simp only [h, cgModeNoun, Bool.false_eq_true, ↓reduceIte] at hre
    simp [nock_exec, genNoun, cgModeNoun, h, hD, hD1, hre, dropArm, comp_h110, eqCode_atom, proxy]

/-- `+set-tag` at its door axis. -/
theorem comp_set_tag_at : slot? 218590 comp.door = some comp.set_tag.arm := by kernel_rfl

/-- The arm `set-tag` builds its gate. -/
theorem comp_set_tag_arm (d : Noun) : nock d comp.set_tag.arm =
    some (C comp.set_tag.battery (C (C (A 0) (A 0)) d)) := by
  nock_open comp.set_tag.arm; simp only [nock_exec]

/-- `+lazy-bound`: `+emit` of a `%hop` to `then.nex`, `+set-tag` of the new
block, and the next whose lazy need is a bond of the new block to
`laz.nex`; the `?>` crashes when `then.nex` has arguments, where the model
is `none`. -/
theorem comp_lazy_bound (hc : CompIn ctx) (x : GenRest) (g : Gen (TreapMap mugF))
    (nex : NextL CSet) (region : List Nat) :
    nock (C lbBat (C (C nex.goal.toNoun (listNoun A region)) (compCore g x ctx))) lbBat
      = (lazyBound nex region g).map fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨laz, ⟨args, there⟩⟩ := nex
  have he := cf_emit (x := x) hc g ⟨[], [], Termin.hop ⟨args, there⟩⟩
  simp only [Blob.toNoun, listNoun, Termin.toNoun, Tag.hop, Jmp.toNoun] at he
  have hst := comp_set_tag x hc (cfEmitG ⟨[], [], Termin.hop ⟨args, there⟩⟩ g) g.bo region
  have hD2 := comp_emit_at
  have hD3 := comp_set_tag_at
  simp only [compCore] at hst ⊢
  generalize comp.door = Dr at hD2 hD3 he hst ⊢
  nock_open lbBat
  cases args with
  | nil =>
    simp only [listNoun] at he
    simp [nock_exec, NextL.goal, CGoalL.toNoun, Jmp.toNoun, listNoun, hD2, hD3, comp_emit_arm, he,
      comp_set_tag_arm, hst, lazyBound, cf_emit_g, setTag, bind, StateT.bind, pure, StateT.pure,
      Lazy.toNoun, Lazy.forksNoun, Lazy.bondsNoun, Sure.toNoun, Sure.bunt, Need.toNoun, Tag.none,
      HoonSet.toNoun_empty, jmp0]
  | cons a rest =>
    simp only [listNoun] at he
    simp [nock_exec, NextL.goal, CGoalL.toNoun, Jmp.toNoun, listNoun, hD2, hD3, comp_emit_arm, he,
      comp_set_tag_arm, hst, lazyBound, cf_emit_g, setTag, bind, StateT.bind]
end Compiler
end Formalization
