import lemmas.Glue.UnaryFactsOf
import lemmas.Glue.Assemble15
import lemmas.Glue.SndFrameOf
import lemmas.Ska.CompEnvCongr
import lemmas.Ska.CompHintWGlue
import lemmas.Ska.RawInvCLKdmSpec
import lemmas.Glue.SplitDefW

/-!
# The mono leaves of `hK` at `FM15` from the end of the whole-subject run (track H1, 2026-12-07)

`hK : ClassLeavesH CSet libP FM FN` (`Glue/Linked17Fin.lean`) at the pair `FM15`, `FN15`
(`classLeaves15_of`, `Glue/Assemble15.lean`) asks `ClassLeaves15`.  Its MONO fields are, by kind:
`totalPlainM`, `totalPlainDM`, `hint.total`, `frag0.total` (T: the pill's `+optimize` returns on the
whole-subject straight), `hint.optIn`, `frag0.optIn` (M: `Opt.OptIn` of it), `hint.entry`, `frag0.entry`
(C: `Opt.EntryOK` of it), `guard` (S: on `PlainDM` since track H2, a THEOREM since track H3, `Glue/SplitDefW.lean`) and `kdm`
(a THEOREM, `Raw.kdmMonoSpec`).

Here every one but `guard` is REDUCED to the facts the gate's own straights ask (`UnaryFacts`,
`Glue/UnaryFactsOf.lean`), asked at the class instead of at the gate's data:

* the totality: `optTotal_finishLUCH` (`optTotal_of_inv` at the whole-subject finish, `StInv`,
  `Acyclic`, `NoLti`, `PassOK` theorems) with `TotFacts` from `unaryFacts_of`: the named premises are
  `UnaryEnd (ClassUD FM)` (`Raw.LUEnd` at the run's end and the straight's robust kids and `RubLoop`)
  and the global `MidKeeps` (**`optTotalMonoH_of_end`**, **`optTotalMono_of_end`** at `finishLUCM`);
* the rings: `UnaryFacts` speaks of the NO-RING finish `finishLUCH env.noRing snd nm`, the leaves of the
  finish at `env`.  **`NoRingRead`** says they are one; it is a THEOREM where every direct callee has no
  ring (**`finishLUCH_noRing_of`**, by `Comp.finishLUCH_congr`): on `PlainCallsM` (no direct call),
  `Frag0B` (no call), `FragXM`, J's hinted classes (`HintTab`, `HintTabW`: `TabOK.ring`), and at a
  no-ring environment (`NoRingM`).  D's class with direct calls `PlainCallsDM` is asked at no-ring
  environments since this track (restated in `Glue/Assemble15.lean`): the top reads its class at
  no-ring environments only (`inFragOnH_noRing`: `inFrag` is at `noRingD`);
* `OptIn` is `TotInv` (from the same facts, `totInv_finishLUCH`) and the bracket of the trace hints
  `∃ K, TrimBr`; the entry (`entryOK_ofK`) is `DefFirst` (from the same facts), `ReadsIn`, `NoPoison`
  and `CelAnn`: these four raw facts of the straight are the named premise **`MonoEntry`**
  (`EntryFacts`), EXECUTED at the whole-subject straights of the tables
  (`checks/Glue/MonoLeavesCheck.lean`).

**`classLeaves15_of_end`**: `ClassLeavesH` at `FM15`, `FN15` from `UnaryEnd` at `FM15`, `MidKeeps`,
`NoRingRead` at the hinted class (a theorem at J's two), `MonoEntry` at `Frag0B` and the hinted class,
and the n-ary `totalPlainN` (the B line's); the guard is the THEOREM `guardMonoC_plainDM` since track H3
(`Glue/SplitDefW.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## The classes read no ring -/

/-- **A `PlainD` nomm has no hint.** -/
theorem plainD_noHint : ∀ (nm : Nomm), Raw.PlainD nm → nm.noHint = true
  | Nomm.n0 _, _ => rfl
  | Nomm.n1 _, _ => rfl
  | Nomm.n3 p, h => by simp only [Nomm.noHint]; exact plainD_noHint p h
  | Nomm.n4 p, h => by simp only [Nomm.noHint]; exact plainD_noHint p h
  | Nomm.n5 p q, h => by simp only [Nomm.noHint, plainD_noHint p h.1, plainD_noHint q h.2, Bool.and_self]
  | Nomm.cons p q, h => by simp only [Nomm.noHint, plainD_noHint p h.1, plainD_noHint q h.2, Bool.and_self]
  | Nomm.n7 p q, h => by simp only [Nomm.noHint, plainD_noHint p h.1, plainD_noHint q h.2, Bool.and_self]
  | Nomm.n10 _ v q, h => by simp only [Nomm.noHint, plainD_noHint v h.1, plainD_noHint q h.2, Bool.and_self]
  | Nomm.n2 p q _, h => by simp only [Nomm.noHint, plainD_noHint p h.1, plainD_noHint q h.2, Bool.and_self]

/-- **A `PlainN` nomm has no direct call.** -/
theorem plainN_callBells : ∀ (nm : Nomm), Comp.PlainN nm → ∀ b, b ∉ Comp.callBells nm
  | Nomm.n0 _, _, _ => by simp [Comp.callBells]
  | Nomm.n1 _, _, _ => by simp [Comp.callBells]
  | Nomm.n3 p, h, b => by simp only [Comp.callBells]; exact plainN_callBells p h b
  | Nomm.n4 p, h, b => by simp only [Comp.callBells]; exact plainN_callBells p h b
  | Nomm.n5 p q, h, b => by
    simp only [Comp.callBells, List.mem_append, not_or]; exact ⟨plainN_callBells p h.1 b, plainN_callBells q h.2 b⟩
  | Nomm.cons p q, h, b => by
    simp only [Comp.callBells, List.mem_append, not_or]; exact ⟨plainN_callBells p h.1 b, plainN_callBells q h.2 b⟩
  | Nomm.n7 p q, h, b => by
    simp only [Comp.callBells, List.mem_append, not_or]; exact ⟨plainN_callBells p h.1 b, plainN_callBells q h.2 b⟩
  | Nomm.n10 _ v q, h, b => by
    simp only [Comp.callBells, List.mem_append, not_or]; exact ⟨plainN_callBells v h.1 b, plainN_callBells q h.2 b⟩
  | Nomm.n2 p q Option.none, h, b => by
    simp only [Comp.callBells, List.mem_append, not_or, List.nil_append]
    exact ⟨plainN_callBells p h.1 b, plainN_callBells q h.2 b⟩
  | Nomm.n2 _ _ (some _), h, _ => h.elim

/-- **The whole-subject finish reads the rings at the direct callees only**: where none of them has
a ring, it is the no-ring finish (`Comp.finishLUCH_congr`). -/
theorem finishLUCH_noRing_of {env : Comp.CallEnv} {snd : SndT} {nm : Nomm}
    (h : ∀ b ∈ Comp.callBells nm, env.ring b = Option.none) :
    Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env snd nm =
      Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env.noRing snd nm :=
  Comp.finishLUCH_congr ⟨fun i hi => ⟨rfl, rfl, h i.1 (callBells_of_infos hi), rfl, fun h => by cases h⟩,
    fun _ _ => rfl, fun h => by cases h⟩ (Comp.SndOn.refl snd nm)

/-- **Named premise (the rings)**: on the class, the whole-subject finish is the no-ring one, which
`UnaryEnd` speaks of. -/
def NoRingRead (FM : MonoClassH) : Prop :=
  ∀ snd env N bl nm, FM snd env N bl nm →
    Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env snd nm =
      Comp.finishLUCH (S := CSet) (Map := TreapMap mugF) env.noRing snd nm

/-- `NoRingRead` where no direct callee of a member has a ring. -/
theorem noRingRead_of {FM : MonoClassH}
    (h : ∀ snd env N bl nm, FM snd env N bl nm → ∀ b ∈ Comp.callBells nm, env.ring b = Option.none) :
    NoRingRead FM :=
  fun snd env N bl nm hf => finishLUCH_noRing_of (h snd env N bl nm hf)

theorem NoRingRead.or {FM GM : MonoClassH} (h : NoRingRead FM) (g : NoRingRead GM) :
    NoRingRead fun snd => orM (FM snd) (GM snd) :=
  fun snd env N bl nm hf => hf.elim (h snd env N bl nm) (g snd env N bl nm)

theorem NoRingRead.sub {FM GM : MonoClassH} (h : NoRingRead FM) (hs : ∀ snd env N bl nm, GM snd env N bl nm →
    FM snd env N bl nm) : NoRingRead GM :=
  fun snd env N bl nm hf => h snd env N bl nm (hs snd env N bl nm hf)

/-- **`NoRingRead` on the call-free nomms** (`pure`: the finish is `finishLU`, which reads no
environment). -/
theorem noRingRead_pure {FM : MonoClassH} (h : ∀ snd env N bl nm, FM snd env N bl nm → nm.pure = true) :
    NoRingRead FM := by
  intro snd env N bl nm hf
  have hp := h snd env N bl nm hf
  have hc := Nomm.noCall_of_pure nm hp
  rw [Comp.finishLUCH_eq env snd (noHint_of_pure hp), Comp.finishLUCH_eq env.noRing snd (noHint_of_pure hp),
    Comp.finishLUCM_eq env (Nomm.noDirect_of_noCall nm hc), Comp.finishLUCM_eq env.noRing (Nomm.noDirect_of_noCall nm hc),
    Comp.finishLUC_eq env hc, Comp.finishLUC_eq env.noRing hc]

theorem noRingRead_frag0B : NoRingRead fun _ => Frag0B := noRingRead_pure fun _ _ _ _ _ hf => hf.1

theorem noRingRead_plainCallsM (lib : Lib) : NoRingRead fun _ => PlainCallsM CSet lib :=
  noRingRead_of fun _ _ _ _ nm hf b hb => (plainN_callBells nm hf.2 b hb).elim

theorem noRingRead_fragXM : NoRingRead fun _ => liftMC (FragXM CSet) :=
  noRingRead_pure fun _ _ _ _ _ hf => Comp.fragX_pure hf.1

/-- J's hinted class: every direct callee is in the table with no ring (`HintTab`). -/
theorem noRingRead_hintClsB (lib : Lib) : NoRingRead fun snd => HintClsB snd lib :=
  noRingRead_of fun _ _ _ _ _ hf b hb => (hf.2.1.1 b hb).1

/-- J's wider hinted class (`HintTabW`). -/
theorem noRingRead_hintClsBX (lib : Lib) : NoRingRead fun snd => HintClsBX snd lib :=
  noRingRead_of fun _ _ _ _ _ hf b hb => (hf.2.1 b hb).1

/-- `NoRingRead` of any class at the environments with no ring (`NoRingM`, `Glue/Assemble15.lean`). -/
theorem noRingRead_noRingM (FM : MonoClassH) : NoRingRead fun snd => andM (FM snd) NoRingM :=
  noRingRead_of fun _ _ _ _ _ hf b _ => hf.2 b

/-- D's class with direct calls is asked at no-ring environments (`PlainCallsDM`). -/
theorem noRingRead_plainCallsDM (lib : Lib) : NoRingRead fun _ => PlainCallsDM CSet lib :=
  noRingRead_of fun _ _ _ _ _ hf b _ => hf.2.2 b

/-- **The top reads its mono class at no-ring environments only**: `LinkedLeft.inFrag` is
`InFragOnH` at `noRingD`, so it holds at the class met with `NoRingM`. -/
theorem inFragOnH_noRing {Ar : ArmsP} {lib : Lib} {D : CompData FinMap (TreapMap mugF) Noun Noun}
    {sn : LongB FinMap → SndT} {N : LongB FinMap → Noun → Noun → Needs} {FM : MonoClassH} {FN : NaryClass}
    {Tr : LongB FinMap → Noun → Noun → Prop} (h : InFragOnH CSet Ar lib (noRingD D) sn N FM FN Tr) :
    InFragOnH CSet Ar lib (noRingD D) sn N (fun snd => andM (FM snd) NoRingM) FN Tr where
  inFragM := fun long jets hot b nm hI hT hr hs => ⟨h.inFragM long jets hot b nm hI hT hr hs, fun _ => rfl⟩
  inFragN := h.inFragN

/-! ## The totality -/

/-- **A mono class as the data of `UnaryEnd`** (the state and the bell are not read). -/
def ClassUD (FM : MonoClassH) : PSt → Bell → Comp.CallEnv → SndT → Nomm → Prop :=
  fun _ _ env snd nm => ∃ N bl, FM snd env N bl nm

/-- `UnaryEnd` is antitone in its data. -/
theorem UnaryEnd.sub {UD UD' : PSt → Bell → Comp.CallEnv → SndT → Nomm → Prop} (h : UnaryEnd UD)
    (hs : ∀ st b env snd nm, UD' st b env snd nm → UD st b env snd nm) : UnaryEnd UD' :=
  fun st b env snd nm hd => h st b env snd nm (hs st b env snd nm hd)

/-- `UnaryEnd` at a class gives it at a smaller one. -/
theorem UnaryEnd.cls {FM GM : MonoClassH} (h : UnaryEnd (ClassUD FM))
    (hs : ∀ snd env N bl nm, GM snd env N bl nm → FM snd env N bl nm) : UnaryEnd (ClassUD GM) :=
  h.sub fun _ _ env snd nm ⟨N, bl, hf⟩ => ⟨N, bl, hs snd env N bl nm hf⟩

/-- **`TotFacts` of a whole-subject straight of the class** (`unaryFacts_of` at the class's data). -/
theorem totFacts_class {FM : MonoClassH} (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF))
    (hU : UnaryEnd (ClassUD FM)) (hR : NoRingRead FM) {snd : SndT} {env : Comp.CallEnv} {N : Needs} {bl : Bell}
    {nm : Nomm} {c : Straight (TreapMap mugF)} (hf : FM snd env N bl nm)
    (hs : Comp.finishLUCH (S := CSet) env snd nm = some c) : TotFacts c :=
  unaryFacts_of hM hDI hU emptySt bl env snd nm c ⟨N, bl, hf⟩ (by rw [← hR snd env N bl nm hf]; exact hs)

/-- **`TotInv` of a whole-subject straight from `TotFacts`** (`StInv` by `finishLUCH_stInv`, `Acyclic`
from it, `NoLti` by `finishLUCH_noLti`, `PassOK` from `DownPar`). -/
theorem totInv_finishLUCH {env : Comp.CallEnv} {snd : SndT} {nm : Nomm} {c : Straight (TreapMap mugF)}
    (h : Comp.finishLUCH (S := CSet) env snd nm = some c) (hF : TotFacts c) : Opt.TotInv c.blocks := by
  obtain ⟨ρ, hI⟩ := Raw.finishLUCH_stInv h (Raw.runLUSt env snd nm)
  exact Opt.totInv_iff.mpr ⟨hF.parNodup, Opt.downPar_passOK hF.downPar, hI.acyclic, hF.downPar, hF.defFirst,
    Comp.finishLUCH_noLti h, hF.defOnceR⟩

/-- **The totality leaf of a class at `finishLUCH`** from `UnaryEnd` at the class, `MidKeeps` and
`NoRingRead` (`optTotal_finishLUCH`, i.e. `optTotal_of_inv`). -/
theorem optTotalMonoH_of_end {FM : MonoClassH} (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF))
    (hU : UnaryEnd (ClassUD FM)) (hR : NoRingRead FM) : ∀ snd, OptTotalMonoH CSet snd (FM snd) :=
  fun _ _ _ _ _ _ hf hs => optTotal_finishLUCH hs (totFacts_class hM hDI hU hR hf hs)

/-- **The totality leaf of a hint-free class at `finishLUCM`** (`finishLUCH_eq`). -/
theorem optTotalMono_of_end {F : MonoClass} (hn : ∀ env N bl nm, F env N bl nm → nm.noHint = true)
    (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF)) (hU : UnaryEnd (ClassUD fun _ => F))
    (hR : NoRingRead fun _ => F) : OptTotalMono CSet F :=
  fun env N bl nm c hf hs => optTotalMonoH_of_end hM hDI hU hR (fun _ _ => false) env N bl nm c hf
    (by rw [Comp.finishLUCH_eq env _ (hn env N bl nm hf)]; exact hs)

/-- **`totalPlainM`**: no premise on the rings (`PlainN` has no direct call). -/
theorem totalPlainM_of (lib : Lib) (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF))
    (hU : UnaryEnd (ClassUD fun _ => PlainCallsM CSet lib)) : OptTotalMono CSet (PlainCallsM CSet lib) :=
  optTotalMono_of_end (fun _ _ _ nm hf => plainD_noHint nm (Raw.plainN_plainD nm hf.2)) hM hDI hU
    (noRingRead_plainCallsM lib)

/-- **`totalPlainDM`** (the class is asked at no-ring environments, `noRingRead_plainCallsDM`). -/
theorem totalPlainDM_of (lib : Lib) (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF))
    (hU : UnaryEnd (ClassUD fun _ => PlainCallsDM CSet lib)) : OptTotalMono CSet (PlainCallsDM CSet lib) :=
  optTotalMono_of_end (fun _ _ _ nm hf => plainD_noHint nm hf.2.1) hM hDI hU (noRingRead_plainCallsDM lib)

/-! ## `OptIn` and the entry -/

/-- **The raw facts of a whole-subject straight besides `TotFacts`** that `OptIn` (the bracket of
the trace hints) and the entry (`entryOK_ofK`: `ReadsIn`, no `~` passed, the cell annotation) ask. -/
structure EntryFacts (c : Straight (TreapMap mugF)) : Prop where
  trimBr : ∃ K, Opt.TrimBr c.blocks K
  readsIn : Compiler.ReadsIn c.nargs c.blocks
  noPoison : NoPoison c.blocks
  celAnn : ∃ K, CelAnn c.blocks K

/-- **Named premise (EXECUTED, `checks/Glue/MonoLeavesCheck.lean`)**: `EntryFacts` of every
whole-subject straight of the class. -/
def MonoEntry (FM : MonoClassH) : Prop :=
  ∀ snd env N bl nm (c : Straight (TreapMap mugF)), FM snd env N bl nm →
    Comp.finishLUCH (S := CSet) env snd nm = some c → EntryFacts c

/-- A straight of a unary finish has one argument. -/
theorem finishLUR_nargs1 {R : Nomm → Comp.CGoalL CSet → List Nat → Comp.CM (TreapMap mugF) (Comp.NextL CSet)}
    {nm : Nomm} {c : Straight (TreapMap mugF)} (h : Comp.finishLUR (S := CSet) R nm = some c) : c.nargs = 1 := by
  unfold Comp.finishLUR at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact (PokeM.toStraightF_this h).2

/-- **`OptIn` of the class** from `TotFacts` (`TotInv`) and the bracket of `EntryFacts`. -/
theorem optInMonoH_of_end {FM : MonoClassH} (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF))
    (hU : UnaryEnd (ClassUD FM)) (hR : NoRingRead FM) (hE : MonoEntry FM) :
    ∀ snd, OptInMonoH CSet (TreapMap mugF) snd (FM snd) :=
  fun snd env N bl nm _ hf hs => Opt.optIn_iff.mpr
    (Opt.DInvR.br (totInv_finishLUCH hs (totFacts_class hM hDI hU hR hf hs)) (hE snd env N bl nm _ hf hs).trimBr)

/-- **The entry of the class** (`entryOK_ofK`) from `DefFirst` of `TotFacts` and `EntryFacts`. -/
theorem entryMonoH_of_end (lib : Lib) {FM : MonoClassH} (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF))
    (hU : UnaryEnd (ClassUD FM)) (hR : NoRingRead FM) (hE : MonoEntry FM) :
    ∀ snd, EntryMonoH CSet (TreapMap mugF) lib snd (FM snd) := by
  intro snd env N bl nm s hf hs x _ σ O gul st t
  have E := hE snd env N bl nm s hf hs
  obtain ⟨K, hK⟩ := E.celAnn
  exact entryOK_ofK (totFacts_class hM hDI hU hR hf hs).defFirst E.readsIn E.noPoison hK
    (by rw [finishLUR_nargs1 (R := Comp.runLCH env snd true Option.none) hs]; simp) lib O gul st t

/-- **`HintLeaves` of a class** (J's hinted class, C's `Frag0B`): its three model facts from
`UnaryEnd`, `MidKeeps`, `NoRingRead` and `MonoEntry`. -/
theorem hintLeaves_of_end {lib : Lib} {HC : SndT → Lib → MonoClass}
    (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF)) (hU : UnaryEnd (ClassUD fun snd => HC snd lib))
    (hR : NoRingRead fun snd => HC snd lib) (hE : MonoEntry fun snd => HC snd lib) : HintLeaves CSet lib HC where
  optIn := optInMonoH_of_end hM hDI hU hR hE
  entry := entryMonoH_of_end lib hM hDI hU hR hE
  total := optTotalMonoH_of_end hM hDI hU hR

/-! ## The class leaves of `FM15` -/

/-- **`ClassLeavesH` at `FM15`, `FN15` from the end of the whole-subject run**: `UnaryEnd` at
`FM15` (`Raw.LUEnd` and the straight's kids), the global `MidKeeps`, `NoRingRead` at the hinted class
(a THEOREM at `HintClsB`, `HintClsBX`), `MonoEntry` at `Frag0B` and the hinted class, the guard on
`PlainDM` (`guardMonoC_plainDM`, a THEOREM since track H3), and the n-ary `totalPlainN`.  `kdm` is `Raw.kdmMonoSpec`. -/
theorem classLeaves15_of_end {lib : Lib} {HC : SndT → Lib → MonoClass}
    (hRaw : ∀ snd, RawMonoH CSet (TreapMap mugF) lib snd (HC snd lib))
    (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF)) (hU : UnaryEnd (ClassUD (FM15 CSet lib HC)))
    (hRH : NoRingRead fun snd => HC snd lib)
    (hE : MonoEntry fun snd => orM Frag0B (HC snd lib))
    (hN : OptTotalNary CSet (PlainCallsN CSet lib)) :
    ClassLeavesH CSet lib (FM15 CSet lib HC) (FN15 CSet lib) :=
  classLeaves15_of hRaw
    { totalPlainM := totalPlainM_of lib hM hDI (hU.cls fun _ _ _ _ nm hf =>
        Or.inl ⟨Or.inr (Or.inl hf), plainD_noHint nm (Raw.plainN_plainD nm hf.2)⟩)
      totalPlainN := hN
      kdm := Raw.kdmMonoSpec
      guard := guardMonoC_plainDM
      totalPlainDM := totalPlainDM_of lib hM hDI (hU.cls fun _ _ _ _ nm hf =>
        Or.inl ⟨Or.inr (Or.inr hf), plainD_noHint nm hf.2.1⟩)
      hint := hintLeaves_of_end hM hDI (hU.cls fun _ _ _ _ _ hf => Or.inr (Or.inr hf)) hRH
        (fun snd env N bl nm c hf hs => hE snd env N bl nm c (Or.inr hf) hs)
      frag0 := hintLeaves_of_end hM hDI (hU.cls fun _ _ _ _ _ hf => Or.inr (Or.inl hf)) noRingRead_frag0B
        (fun snd env N bl nm c hf hs => hE snd env N bl nm c (Or.inl hf) hs) }

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.plainD_noHint
open Formalization SkaModel Glue in
#check @Glue.plainN_callBells
open Formalization SkaModel Glue in
#check @Glue.finishLUCH_noRing_of
open Formalization SkaModel Glue in
#check @Glue.NoRingRead
open Formalization SkaModel Glue in
#check @Glue.noRingRead_pure
open Formalization SkaModel Glue in
#check @Glue.noRingRead_hintClsBX
open Formalization SkaModel Glue in
#check @Glue.inFragOnH_noRing
open Formalization SkaModel Glue in
#check @Glue.noRingRead_plainCallsDM
open Formalization SkaModel Glue in
#check @Glue.ClassUD
open Formalization SkaModel Glue in
#check @Glue.totFacts_class
open Formalization SkaModel Glue in
#check @Glue.totInv_finishLUCH
open Formalization SkaModel Glue in
#check @Glue.optTotalMonoH_of_end
open Formalization SkaModel Glue in
#check @Glue.optTotalMono_of_end
open Formalization SkaModel Glue in
#check @Glue.totalPlainM_of
open Formalization SkaModel Glue in
#check @Glue.totalPlainDM_of
open Formalization SkaModel Glue in
#check @Glue.EntryFacts
open Formalization SkaModel Glue in
#check @Glue.MonoEntry
open Formalization SkaModel Glue in
#check @Glue.finishLUR_nargs1
open Formalization SkaModel Glue in
#check @Glue.optInMonoH_of_end
open Formalization SkaModel Glue in
#check @Glue.entryMonoH_of_end
open Formalization SkaModel Glue in
#check @Glue.hintLeaves_of_end
open Formalization SkaModel Glue in
#check @Glue.classLeaves15_of_end
open Formalization SkaModel Glue in
#print axioms Glue.classLeaves15_of_end
open Formalization SkaModel Glue in
#print axioms Glue.inFragOnH_noRing
open Formalization SkaModel Glue in
#print axioms Glue.noRingRead_hintClsBX
