import lemmas.Ska.RawInvCLRunLD
import lemmas.Ska.RawInvCLCallDM
import lemmas.Ska.RawInvCLTopN
import lemmas.Ska.RawInvCLKdmBlocks

/-!
# The liveness of the n-ary runs with direct calls (`runLCM env false` on `PlainD`)

README Gaps 14 (b), track D (fork `kxl`).  The run of `+run` with `mono` `|`
(`runLC`, `finishLFC`) on `PlainD`: a direct call goes through `callL`'s
branch with a bell (the drop, or the `%cal` block of `+kerf`, a `%jmp` under
`%done`).

* `KxlFL`: the frame and the labels of every run of `runLCM env false` on
  `PlainD` (proved in `RawInvCLRunLN.lean`), as a class.
* The arms: those of `liveRun_plainOfL` (`RawInvCLRunL.lean`,
  `RawInvCLConsArm.lean`, `RawInvCLTen.lean`) over any model of the run, at
  `lcModM env false` with `KxlFL.fr` and `KxlFL.lb`.
* The direct call: `kxl_il_sure_after`, `kxl_il_glue` (`il_lazyReg_after`,
  `il_glue` for a sure need with several registers), `kxl_tailN` (the chain
  `q`, `+past`, `p` for "`sub-ned` at the continuation", `+copy`),
  `kxl_callBlock` (`+need-ord-alloc-regs` and the call block), `kxl_callL`.
* **`liveRunF_plainD_of`**, **`optIn_finishLFC_ofD`**,
  **`readsIn_finishLFC_ofD`**: from the frame and the labels.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The frame and the labels of every run of `runLCM env false` on
`PlainD`.** -/
class KxlFL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv) :
    Prop where
  fr : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env false sup nm)
  lb : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), HRL (Map := Map) (runLCM (S := S) env false sup nm)

/-! ## The liveness with direct calls -/

/-- **`LRL` for `runLCM env false`.** -/
abbrev kxlLRLF (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (sup : Option Nomm) (nm : Nomm) : Prop :=
  LRLR S Map (runLCM env false) sup nm

theorem kxl_lrl_of_lr {env : CallEnv} [KxlFL S Map env] {sup : Option Nomm} {nm : Nomm}
    (h : LiveRun (Map := Map) IL JL (runLCM (S := S) env false sup nm)) : kxlLRLF S Map env sup nm :=
  fun K goal region g0 g1 nex hI _ hr => h K goal region g0 g1 nex hI hr

/-- **`%0`, both halves** (the run of `runLC`). -/
theorem kxl_liveRun_n0 (env : CallEnv) [KxlFL S Map env] (sup : Option Nomm) (ax : Nat) :
    LiveRun (Map := Map) IL JL (runLCM (S := S) env false sup (Nomm.n0 ax)) := by
  intro K goal region g0 g1 nex hI h
  rw [runLCM_false env (Nomm.n0 ax) sup goal region] at h
  exact liveRun_n0 env sup ax K goal region g0 g1 nex hI h

/-- **`%1`, both halves** (the run of `runLC`). -/
theorem kxl_liveRun_n1 (env : CallEnv) [KxlFL S Map env] (sup : Option Nomm) (k : Noun) :
    LiveRun (Map := Map) IL JL (runLCM (S := S) env false sup (Nomm.n1 k)) := by
  intro K goal region g0 g1 nex hI h
  rw [runLCM_false env (Nomm.n1 k) sup goal region] at h
  exact liveRun_n1 env sup k K goal region g0 g1 nex hI h

/-! ## The induction -/

/-- **The arms not closed yet, in the `LRL` form.** -/
structure kxlArmsLL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv) :
    Prop where
  cons : ∀ sup p q, PlainD p → PlainD q → kxlLRLF S Map env sup p → kxlLRLF S Map env sup q →
    kxlLRLF S Map env sup (Nomm.cons p q)
  n10 : ∀ sup a v q, PlainD v → PlainD q → kxlLRLF S Map env sup v → kxlLRLF S Map env sup q →
    kxlLRLF S Map env sup (Nomm.n10 a v q)
  dm : ∀ sup p q b key, PlainD p → PlainD q → kxlLRLF S Map env sup p → kxlLRLF S Map env sup q →
    kxlLRLF S Map env sup (Nomm.n2 p q (some (b, key)))

/-- **The run-level liveness with calls on all of `PlainD`**, with the label
clause, from the arms not closed yet. -/
theorem kxl_liveRun_plainOfL (env : CallEnv) [KxlFL S Map env] (A : kxlArmsLL S Map env) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), kxlLRLF S Map env sup nm
  | Nomm.n0 ax, _, sup => kxl_lrl_of_lr (kxl_liveRun_n0 env sup ax)
  | Nomm.n1 k, _, sup => kxl_lrl_of_lr (kxl_liveRun_n1 env sup k)
  | Nomm.n3 p, h, sup => liveRun_n3L (lcModM env false) sup collapseSpecL forlSpecL (kxl_liveRun_plainOfL env A p h sup)
  | Nomm.n4 p, h, sup => liveRun_n4L (lcModM env false) sup collapseSpecL (kxl_liveRun_plainOfL env A p h sup)
  | Nomm.n5 p q, h, sup =>
    liveRun_n5L (lcModM env false) (KxlFL.fr (S := S) (Map := Map) (env := env)) (KxlFL.lb (S := S) (Map := Map) (env := env)) sup h.1 h.2 (kxl_liveRun_plainOfL env A p h.1 sup) (kxl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.cons p q, h, sup =>
    A.cons sup p q h.1 h.2 (kxl_liveRun_plainOfL env A p h.1 sup) (kxl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n7 p q, h, sup =>
    liveRun_n7L (lcModM env false) (KxlFL.fr (S := S) (Map := Map) (env := env)) (KxlFL.lb (S := S) (Map := Map) (env := env)) sup h.2 (kxl_liveRun_plainOfL env A q h.2 (some p)) (kxl_liveRun_plainOfL env A p h.1 sup)
  | Nomm.n10 a v q, h, sup =>
    A.n10 sup a v q h.1 h.2 (kxl_liveRun_plainOfL env A v h.1 sup) (kxl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n2 p q Option.none, h, sup =>
    liveRun_n2L (lcModM env false) (KxlFL.fr (S := S) (Map := Map) (env := env)) (KxlFL.lb (S := S) (Map := Map) (env := env)) sup h.1 h.2 (kxl_liveRun_plainOfL env A p h.1 sup) (kxl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n2 p q (some (b, key)), h, sup =>
    A.dm sup p q b key h.1 h.2 (kxl_liveRun_plainOfL env A p h.1 sup) (kxl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n6 _ _ _, h, _ => h.elim
  | Nomm.n11s _ _ _, h, _ => h.elim
  | Nomm.n11d _ _ _ _, h, _ => h.elim
  | Nomm.n12 _ _, h, _ => h.elim
  | Nomm.mean _ _ _ _ _, h, _ => h.elim

/-- The cons and `%10` arms in the `kxlLRLF` form, from the specs of
`+split` and `+into`. -/
theorem kxl_armsLL_of (env : CallEnv) [KxlFL S Map env] (hS : SplitSpecL S Map) (hI : IntoSpecL S Map) :
    (∀ sup p q, PlainD p → PlainD q → kxlLRLF S Map env sup p → kxlLRLF S Map env sup q →
      kxlLRLF S Map env sup (Nomm.cons p q)) ∧
    (∀ sup a v q, PlainD v → PlainD q → kxlLRLF S Map env sup v → kxlLRLF S Map env sup q →
      kxlLRLF S Map env sup (Nomm.n10 a v q)) :=
  ⟨fun sup _ _ hp hq ihp ihq => liveRun_consL (lcModM env false) (KxlFL.fr (S := S) (Map := Map) (env := env)) (KxlFL.lb (S := S) (Map := Map) (env := env)) sup hp hq ihp ihq hS, armsL_n10L hI (lcModM env false) (KxlFL.fr (S := S) (Map := Map) (env := env)) (KxlFL.lb (S := S) (Map := Map) (env := env))⟩

/-! ## The direct call (`callL` with a bell) -/

/-- **The goal "`s` at `j`" after a run with the frame** (`il_lazyReg_after`
for a sure need with several registers). -/
theorem kxl_il_sure_after {K : Nat → Nat → Prop} {goal goal' : CGoalL S} {g0 g1 : Comp.Gen Map} {s : Sure S}
    {j : Jmp} (hI : IL K goal' g1) (hF : FrL goal g0 g1) (hds : Distinct s.ned)
    (hr : ∀ y, NMem s.ned y → y < g0.re ∧ ¬ Defd g0.blocks y ∧ HoonMap.get g0.cond y = Option.none ∧ ¬ GRegL goal y)
    (hj : Fresh g1 j) :
    IL K (CGoalL.next (ofSure s) j) g1 := by
  obtain ⟨hre, hc, hD⟩ := hF
  have hk1 : ∀ y, NMem s.ned y → HoonMap.get g1.cond y = Option.none := by
    intro y hy
    cases e : HoonMap.get g1.cond y with
    | none => rfl
    | some v =>
      rcases hc y v e with h | h
      · rw [(hr y hy).2.2.1] at h; cases h
      · have := (hr y hy).1; omega
  refine ⟨hI.ats, hI.regs, fun k v hk => ?_, hI.kvan, hj, ?_, fun e he => ?_⟩
  · obtain ⟨k1, k2, -, k4, k5⟩ := hI.cond k v hk
    refine ⟨k1, k2, fun hg => ?_, k4, k5⟩
    have e := gregL_ofSure.mp hg
    rw [hk1 k e] at hk; cases hk
  · rw [entries_ofSure]; exact List.pairwise_singleton _ _
  · rw [entries_ofSure, List.mem_singleton] at he
    subst he
    obtain ⟨b, hb, hp, -⟩ := hj
    refine ⟨⟨b, hb, hp⟩, hds, fun y hy => ?_⟩
    obtain ⟨h1, h2, -, h4⟩ := hr y hy
    refine ⟨Nat.lt_of_lt_of_le h1 hre, fun hdy => ?_⟩
    rcases hD y hdy with h | h | h
    · exact h2 h
    · omega
    · exact h4 h

/-- **The glue** (`il_glue` for a sure need with several registers). -/
theorem kxl_il_glue {K K' : Nat → Nat → Prop} {second : Lazy S} {th : Jmp} {s : Sure S} {g5 g6 : Comp.Gen Map}
    {np : NextL S} (hI : IL K (CGoalL.next second th) g5) (hJ : IL K' np.goal g6) (hK : ∀ x y, K x y → K' x y)
    (hF : FrX (CGoalL.next (ofSure s) th) g5 g6 np) (hKP : KP g5 g6)
    (hrs : ∀ y, LReg second y → ¬ NMem s.ned y) : IL K (CGoalL.next second th) g6 := by
  obtain ⟨hD, -⟩ := hF
  obtain ⟨hre, hc, hdf⟩ := frL_iff.mp hD
  obtain ⟨hfr, hna, hent⟩ := (hI.goal : GoalL g5 (CGoalL.next second th))
  refine ⟨hJ.ats, hJ.regs, fun k v hk => ?_, ⟨fun k r hk h => hJ.kvan.van k r hk (hK _ _ h)⟩,
    fresh_kp hfr hKP, hna, fun e he => ?_⟩
  · obtain ⟨k1, k2, -, k4, k5⟩ := hJ.cond k v hk
    refine ⟨k1, k2, fun hg => ?_, k4, k5⟩
    rcases hc k v hk with h | h
    · exact (hI.cond k v h).2.2.1 hg
    · have := (hI.greg_lt hg).1; omega
  · obtain ⟨⟨b, hb, hp⟩, hds, hr⟩ := hent e he
    obtain ⟨b', hb', hp', -⟩ := hKP.2.2 _ b hb
    refine ⟨⟨b', hb', hp'.trans hp⟩, hds, fun r hm => ⟨Nat.lt_of_lt_of_le (hr r hm).1 hre, fun hd => ?_⟩⟩
    rcases hdf r hd with h | h | h
    · exact (hr r hm).2 h
    · have := (hr r hm).1; omega
    · exact hrs r (gregL_next.mp ⟨e, he, hm⟩) (gregL_ofSure.mp h)

/-- **The first run of the chain** from the goal "nothing at `j`". -/
theorem kxl_lrl_fol (env : CallEnv) [KxlFL S Map env] (sup : Option Nomm) {q : Nomm} (ihq : kxlLRLF S Map env sup q)
    {K : Nat → Nat → Prop} {j : Jmp} {region : List Nat} {g3 g4 : Comp.Gen Map} {nq : NextL S}
    (hI : IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) g3)
    (h : kdlFol q (runLCM (S := S) (Map := Map) env false sup q) (CGoalL.next (ofSure Sure.bunt) j) region g3 =
      some (nq, g4)) :
    JL K nq g4 ∧ LiveC K (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) g3 g4 nq := by
  simp only [kdlFol] at h
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, liveC_refl⟩
  · exact ihq K _ region g3 g4 nq hI (lg_ofSure _ _ _) h

/-- **The chain of the drop path**: `kdlFol` from "nothing at `j`",
`+past`, `p` for "nothing at the continuation", `+copy`. -/
theorem kxl_tailB (env : CallEnv) [KxlFL S Map env] (sup : Option Nomm) {p q : Nomm} (hp : PlainD p) (hq : PlainD q)
    (ihp : kxlLRLF S Map env sup p) (ihq : kxlLRLF S Map env sup q) {K : Nat → Nat → Prop} {region : List Nat}
    {j : Jmp} {g3 g4 g5 g6 g7 : Comp.Gen Map} {nq nq' np nex : NextL S}
    (hI : IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) g3)
    (h1 : kdlFol q (runLCM (S := S) (Map := Map) env false sup q) (CGoalL.next (ofSure Sure.bunt) j) region g3 =
      some (nq, g4))
    (h2 : pastL env.cod nq p region g4 = some (nq', g5))
    (h3 : runLCM env false sup p (CGoalL.next (ofSure (Sure.bunt : Sure S)) nq'.th) region g5 = some (np, g6))
    (h4 : copyL np nq'.laz g6 = some (nex, g7)) :
    JL K nex g7 ∧ ∀ r, LiveK (unpM g7) (fun x y => K x y ∨ lazK nex.th.there nex.laz x y) nex.th.there r →
      GLiveKL (unpM g3) K (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) r := by
  obtain ⟨Jq, Lq⟩ := kxl_lrl_fol env sup ihq hI h1
  obtain ⟨Ip, Lpast⟩ := pastL_spec Jq h2
  obtain ⟨-, -, -, lq1, lq2⟩ := (kdl_hrl_fol q ((KxlFL.lb (S := S) (Map := Map) (env := env)) q hq sup)
    (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) region).run g3 nq g4 hI.ats
    ⟨hI.goal.1, lg_ofSure _ _ _⟩ h1
  obtain ⟨LU2, -⟩ := lab_pastL h2 lq1 lq2
  rcases nq' with ⟨second, ⟨a2, s2⟩⟩
  obtain ⟨_, _, _, ha2⟩ := (Ip.goal : GoalL g5 (CGoalL.next second ⟨a2, s2⟩)).1
  simp only at ha2
  subst ha2
  have hsl : ∀ y, LReg second y → y < g5.re := by
    intro y hy
    rcases hy with hy | ⟨e, he, hy⟩
    · exact (((Ip.goal : GoalL g5 (CGoalL.next second (⟨[], s2⟩ : Jmp))).2.2 _ List.mem_cons_self).2.2 y hy).1
    · exact (((Ip.goal : GoalL g5 (CGoalL.next second (⟨[], s2⟩ : Jmp))).2.2 e
        (List.mem_cons_of_mem _ he)).2.2 y hy).1
  have Ip' : IL (fun x y => K x y ∨ lazK s2 second x y)
      (CGoalL.next (ofSure (Sure.bunt : Sure S)) (⟨[], s2⟩ : Jmp)) g5 := kdm_il_bunt (il_addKills Ip)
  obtain ⟨Jp, Lp⟩ := ihp _ _ region g5 g6 np Ip' (lg_ofSure _ _ _) h3
  have Fp := (KxlFL.fr (S := S) (Map := Map) (env := env)) p hp sup _ region g5 g6 np h3
  obtain ⟨-, KP56, -, LU1, -⟩ := ((KxlFL.lb (S := S) (Map := Map) (env := env)) p hp sup
    (CGoalL.next (ofSure (Sure.bunt : Sure S)) (⟨[], s2⟩ : Jmp)) region).run g5 np g6 Ip.ats
    ⟨Ip.goal.1, lg_ofSure _ _ _⟩ h3
  have hrs : ∀ y, LReg second y → y ≠ g5.re := fun y hy e => by have := hsl y hy; omega
  have Ig : IL K (CGoalL.next second (jmp0 s2)) g6 :=
    il_glue (rp := g5.re) Ip Jp (fun x y h => Or.inl h) (kdm_frX_bunt Fp) KP56 hrs
  have TA : TreesApart np.th.there np.laz s2 second := by
    intro e he e' he' y hy hy'
    have hg : GRegL (CGoalL.next np.laz np.th) y := ⟨e, he, hy⟩
    have hlt := ((Ip.goal : GoalL g5 (CGoalL.next second (⟨[], s2⟩ : Jmp))).2.2 e' he').2.2 y hy'
    rcases Fp.2 y hg with h | h
    · exact lReg_bunt (gregL_next.mp h)
    · have := hlt.1; omega
  obtain ⟨Inex, Lc⟩ := (copyL_spec (S := S) (Map := Map)) K np second s2 g6 g7 nex
    (Jp.monoK fun x y h => Or.inl h) Ig TA LU1 LU2 h4
  refine ⟨Inex, fun r hl => ?_⟩
  have h5 : LiveK (unpM g5) (fun x y => (K x y ∨ lazK s2 second x y) ∨
      lazK s2 (ofSure (Sure.bunt : Sure S)) x y) s2 r := Lp r (Lc r hl)
  have h5' : LiveK (unpM g5) (fun x y => K x y ∨ lazK s2 second x y) s2 r := h5.mono fun x y h => Or.inl h
  exact Lq r (Lpast r h5')

/-- **The chain of the `monoBlocks` path**: `kdlFol` from "nothing at `j`",
`+past`, `p` for "`rp` at the continuation", `+copy`. -/
theorem kxl_tailN (env : CallEnv) [KxlFL S Map env] (sup : Option Nomm) {p q : Nomm} (hp : PlainD p) (hq : PlainD q)
    (ihp : kxlLRLF S Map env sup p) (ihq : kxlLRLF S Map env sup q) {K : Nat → Nat → Prop} {region : List Nat}
    {s : Sure S} {j : Jmp} {g3 g4 g5 g6 g7 : Comp.Gen Map} {nq nq' np nex : NextL S}
    (hI : IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) g3)
    (hds : Distinct s.ned)
    (hrp : ∀ y, NMem s.ned y → y < g3.re ∧ ¬ Defd g3.blocks y ∧ HoonMap.get g3.cond y = Option.none)
    (h1 : kdlFol q (runLCM (S := S) (Map := Map) env false sup q) (CGoalL.next (ofSure Sure.bunt) j) region g3 =
      some (nq, g4))
    (h2 : pastL env.cod nq p region g4 = some (nq', g5))
    (h3 : runLCM env false sup p (CGoalL.next (ofSure s) nq'.th) region g5 = some (np, g6))
    (h4 : copyL np nq'.laz g6 = some (nex, g7)) :
    JL K nex g7 ∧ ∀ r, LiveK (unpM g7) (fun x y => K x y ∨ lazK nex.th.there nex.laz x y) nex.th.there r →
      ¬ NMem s.ned r ∧ GLiveKL (unpM g3) K (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) r := by
  obtain ⟨Jq, Lq⟩ := kxl_lrl_fol env sup ihq hI h1
  obtain ⟨Ip, Lpast⟩ := pastL_spec Jq h2
  have Fq := kdl_frame_fol q ((KxlFL.fr (S := S) (Map := Map) (env := env)) q hq sup) _ region g3 g4 nq h1
  have Dpast := frame_pastL h2
  obtain ⟨-, -, -, lq1, lq2⟩ := (kdl_hrl_fol q ((KxlFL.lb (S := S) (Map := Map) (env := env)) q hq sup)
    (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) region).run g3 nq g4 hI.ats
    ⟨hI.goal.1, lg_ofSure _ _ _⟩ h1
  obtain ⟨LU2, -⟩ := lab_pastL h2 lq1 lq2
  rcases nq' with ⟨second, ⟨a2, s2⟩⟩
  obtain ⟨_, _, _, ha2⟩ := (Ip.goal : GoalL g5 (CGoalL.next second ⟨a2, s2⟩)).1
  simp only at ha2
  subst ha2
  have hrs : ∀ y, LReg second y → ¬ NMem s.ned y := by
    intro y hy e
    rcases Fq.2 y (gregL_goal.mpr (Dpast.2 y hy)) with h | h
    · exact lReg_bunt (gregL_next.mp h)
    · have := (hrp y e).1; omega
  have FL : FrL (CGoalL.next (ofSure (Sure.bunt : Sure S)) j) g3 g5 :=
    frL_iff.mpr ((frL_iff.mp Fq.1).trans (Dpast.1.mono fun y h => h.elim))
  have Ip' : IL (fun x y => K x y ∨ lazK s2 second x y)
      (CGoalL.next (ofSure s) (⟨[], s2⟩ : Jmp)) g5 :=
    kxl_il_sure_after (il_addKills Ip) FL hds
      (fun y hy => ⟨(hrp y hy).1, (hrp y hy).2.1, (hrp y hy).2.2, fun hg => lReg_bunt (gregL_next.mp hg)⟩) Ip.goal.1
  obtain ⟨Jp, Lp⟩ := ihp _ _ region g5 g6 np Ip' (lg_ofSure _ _ _) h3
  have Fp := (KxlFL.fr (S := S) (Map := Map) (env := env)) p hp sup _ region g5 g6 np h3
  obtain ⟨-, KP56, -, LU1, -⟩ := ((KxlFL.lb (S := S) (Map := Map) (env := env)) p hp sup
    (CGoalL.next (ofSure s) (⟨[], s2⟩ : Jmp)) region).run g5 np g6 Ip.ats
    ⟨Ip.goal.1, lg_ofSure _ _ _⟩ h3
  have Ig : IL K (CGoalL.next second (jmp0 s2)) g6 :=
    kxl_il_glue Ip Jp (fun x y h => Or.inl h) Fp KP56 hrs
  have TA : TreesApart np.th.there np.laz s2 second := by
    intro e he e' he' y hy hy'
    have hg : GRegL (CGoalL.next np.laz np.th) y := ⟨e, he, hy⟩
    have hlt := ((Ip.goal : GoalL g5 (CGoalL.next second (⟨[], s2⟩ : Jmp))).2.2 e' he').2.2 y hy'
    rcases Fp.2 y hg with h | h
    · exact hrs y ((gregL_next (th := jmp0 s2)).mp ⟨e', he', hy'⟩) (gregL_ofSure.mp h)
    · have := hlt.1; omega
  obtain ⟨Inex, Lc⟩ := (copyL_spec (S := S) (Map := Map)) K np second s2 g6 g7 nex
    (Jp.monoK fun x y h => Or.inl h) Ig TA LU1 LU2 h4
  refine ⟨Inex, fun r hl => ?_⟩
  have h5 : LiveK (unpM g5) (fun x y => (K x y ∨ lazK s2 second x y) ∨
      lazK s2 (ofSure s) x y) s2 r := Lp r (Lc r hl)
  have hne' : ¬ NMem s.ned r := fun e => h5.nk (Or.inr (lazK_ofSure.mpr ⟨rfl, e⟩))
  have h5' : LiveK (unpM g5) (fun x y => K x y ∨ lazK s2 second x y) s2 r := h5.mono fun x y h => Or.inl h
  exact ⟨hne', Lq r (Lpast r h5')⟩

/-! ## The call block -/

/-- **The `callOp` block after `+kerf`** (`%next`, `%pick`, and `%done` with a memo key), at
any memo key: the goal "nothing at the block" holds `IL`; a register live there that is no
register of the callee's need is one the goal may leave live; the need's registers stay below
`re`, undefined and no key. -/
theorem kxl_cb_kerf {K : Nat → Nat → Prop} {goal : CGoalL S} {b : Bell} {key : Option Noun} {subNed : Need}
    {g1 g2 : Comp.Gen Map} {cb : Nat} (hI : IL K goal g1)
    (hN : ∀ y, NMem subNed y → y < g1.re ∧ ¬ Defd g1.blocks y ∧ HoonMap.get g1.cond y = Option.none ∧ ¬ GRegL goal y)
    (hv : CellKeyArgs key (flattenNeed subNed))
    (h : (do
        let nex ← simpleNextL goal
        let (out, pro) ← kerf nex
        emit ⟨[], [callOp b key Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ : CM Map Nat) g1 =
      some (cb, g2)) :
    IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) g2 ∧
    (∀ r, ¬ NMem subNed r → GLiveKL (unpM g2) K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) r →
      GLiveKL (unpM g1) K goal r) ∧
    ∀ y, NMem subNed y → y < g2.re ∧ ¬ Defd g2.blocks y ∧ HoonMap.get g2.cond y = Option.none := by
  obtain ⟨nex, ga, ha, h⟩ := bind_some h
  obtain ⟨⟨out, pro⟩, gb, hb, he⟩ := bind_some h
  have Ia : IL K nex.goal ga := il_simpleNextL hI ha
  have La : LiveC K goal g1 ga nex := liveC_simpleNextL hI ha
  obtain ⟨Ib, Lb⟩ := kerfSpecL K nex ga gb out pro Ia hb
  have Fa := frame_simpleNextL ha
  have Fb := frame_kerf hb
  have hd : gb.drop = false := Ib.ats.1
  obtain ⟨hF, -, -⟩ := (Ib.goal : GoalL gb (CGoalL.next (ofSure (lazyReg (S := S) pro)) (jmp0 out)))
  obtain ⟨bt, hbt, -, -⟩ := hF
  obtain ⟨hpl, hkpro⟩ := Ib.entry_regs (o := out) _ List.mem_cons_self pro rfl
  have hNb : ∀ y, NMem subNed y →
      y < gb.re ∧ ¬ Defd gb.blocks y ∧ HoonMap.get gb.cond y = Option.none ∧ y ≠ pro := by
    intro y hy
    obtain ⟨n1, n2, n3, n4⟩ := hN y hy
    obtain ⟨a1, a2, a3⟩ := df_keep Fa.1 n1 (fun h => h) n2 n3
    have hlr : ¬ (ga.re ≤ y ∨ LReg nex.laz y) := by
      rintro (h | h)
      · omega
      · rcases Fa.2 y (gregL_goal.mpr h) with h' | h'
        · exact n4 h'
        · omega
    obtain ⟨b1, b2, b3⟩ := df_keep Fb.1 a1 hlr a2 a3
    refine ⟨b1, b2, b3, fun e => ?_⟩
    subst e
    rcases Fb.2 with h' | h'
    · exact hlr (Or.inl h')
    · exact hlr (Or.inr h')
  simp only [emit_apply, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hdefs : blockDefs (⟨[], [callOp b key Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ : Blob) =
      [pro] := by
    simp [blockDefs, aliasDst_callOp]
  have hin : BlobIn (fun r => r < gb.re ∧ HoonMap.get gb.cond r = Option.none)
      (⟨[], [callOp b key Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ : Blob) := by
    refine ⟨fun x hx => by simp at hx, ?_, fun x hx => by simp [jmp0] at hx⟩
    intro q hq' x hx
    simp only [List.mem_singleton] at hq'
    subst hq'
    rcases poleRegs_callOp_none hv x hx with hx | hx
    · subst hx; exact ⟨hpl, hkpro⟩
    · exact ⟨(hNb x (kmb_mem_flatten _ _ hx)).1, (hNb x (kmb_mem_flatten _ _ hx)).2.2.1⟩
  have hren := kmb_ren_self hin
  refine ⟨il_emitGoal' (R := gb.re) Ib (Nat.le_refl _) rfl (batc_fresh fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj
      subst hj; exact Ib.goal.1) (hin.mono fun _ h => h.1)
      (fun r hr => by rw [hdefs, List.mem_singleton] at hr; subst hr; exact hkpro)
      (fun r hr => hr.elim) trivial, fun r hr hl => ?_, fun y hy => ?_⟩
  · refine La r (Lb r ?_)
    refine liveC_emitX Ib _ (Sure.bunt : Sure S) (NMem subNed) (fun y hy hn' hx => ?_) (fun j hj => ?_) r hr hl
    · rw [hren] at hy
      obtain ⟨-, hy | ⟨-, hy⟩⟩ := hy
      · exact (hx (kmb_mem_flatten _ _ (opsRF_callOp_none hv hy))).elim
      · simp [finRegs, jmpRegs, jmp0] at hy
    · rw [hren] at hj
      simp only [getJmps, List.mem_singleton] at hj
      subst hj
      refine ⟨Ib.lab hbt, fun y hl hdf _ _ => ?_⟩
      have hyp : y ≠ pro := by
        intro e; apply hdf
        rw [hren, hdefs, e, List.mem_singleton]
      exact hl.mono_r fun x hx => hx.elim id fun hz => (hyp (lazK_ofSure.mp hz).2).elim
  · obtain ⟨n1, n2, n3, n4⟩ := hNb y hy
    refine ⟨n1, fun hd' => ?_, n3⟩
    have e := (defd_put (b := (⟨[], [callOp b key Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ : Blob))
      Ib.ats.free (r := y)).mp (by simpa [Gen.emitted, hd] using hd')
    rcases e with e | e
    · exact n2 e
    · rw [hdefs, List.mem_singleton] at e; exact n4 e

/-- **The `%jmp` block under `%done`**: the goal "nothing at the block"
holds `IL`; only the callee's need's registers are live there. -/
theorem kxl_cb_done {K : Nat → Nat → Prop} {b : Bell} {subNed : Need} {g1 g2 : Comp.Gen Map}
    {cb : Nat} (hI : IL K (CGoalL.done : CGoalL S) g1)
    (hN : ∀ y, NMem subNed y → y < g1.re ∧ ¬ Defd g1.blocks y ∧ HoonMap.get g1.cond y = Option.none)
    (h : (emit ⟨[], [], Termin.jmp b (flattenNeed subNed)⟩ : CM Map Nat) g1 = some (cb, g2)) :
    IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) g2 ∧
    (∀ r, ¬ NMem subNed r → GLiveKL (unpM g2) K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) r →
      GLiveKL (unpM g1) K (CGoalL.done : CGoalL S) r) ∧
    ∀ y, NMem subNed y → y < g2.re ∧ ¬ Defd g2.blocks y ∧ HoonMap.get g2.cond y = Option.none := by
  have hd : g1.drop = false := hI.ats.1
  simp only [emit_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hdefs : blockDefs (⟨[], [], Termin.jmp b (flattenNeed subNed)⟩ : Blob) = [] := by simp [blockDefs]
  have hin : BlobIn (fun r => r < g1.re ∧ HoonMap.get g1.cond r = Option.none)
      (⟨[], [], Termin.jmp b (flattenNeed subNed)⟩ : Blob) :=
    blobIn_nil_fin fun x hx => ⟨(hN x (kmb_mem_flatten _ _ hx)).1, (hN x (kmb_mem_flatten _ _ hx)).2.2⟩
  have hren := kmb_ren_self hin
  refine ⟨il_emitGoal' (R := g1.re) hI (Nat.le_refl _) rfl (batc_fresh fun j hj => by simp [finJumps] at hj)
      (hin.mono fun _ h => h.1) (fun r hr => by rw [hdefs] at hr; exact absurd hr List.not_mem_nil)
      (fun r hr => hr.elim) trivial, fun r hr hl => ?_, fun y hy => ?_⟩
  · have hget := unpM_emitted_self (g := g1) hd (⟨[], [], Termin.jmp b (flattenNeed subNed)⟩ : Blob)
    rw [hren] at hget
    rcases kmb_live_at hget hl with h | ⟨j, hj, -⟩
    · obtain ⟨-, h | ⟨-, h⟩⟩ := h
      · exact h.elim
      · exact (hr (kmb_mem_flatten _ _ h)).elim
    · simp [getJmps] at hj
  · obtain ⟨n1, n2, n3⟩ := hN y hy
    exact ⟨n1, fun hd' => n2 ((defd_emitted_nil hI.ats hdefs).mp hd'), n3⟩

/-! ## The arm -/

/-- **The chain after the call block** (`kdm_dmPath` for `callL`). -/
theorem kxl_calRest (env : CallEnv) [KxlFL S Map env] (sup : Option Nomm) {p q : Nomm}
    (hp : PlainD p) (hq : PlainD q) (ihp : kxlLRLF S Map env sup p) (ihq : kxlLRLF S Map env sup q)
    {K : Nat → Nat → Prop} (goal : CGoalL S) (region : List Nat) {subNed : Need} {cb : Nat}
    {g0 gb g' : Comp.Gen Map} {nex : NextL S}
    (O1 : IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) gb)
    (O2 : ∀ r, ¬ NMem subNed r → GLiveKL (unpM gb) K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) r →
      GLiveKL (unpM g0) K goal r)
    (O3 : Distinct subNed)
    (O4 : ∀ y, NMem subNed y → y < gb.re ∧ ¬ Defd gb.blocks y ∧ HoonMap.get gb.cond y = Option.none)
    (h : ((if safeFolFol q = true then pure ⟨ofSure Sure.bunt, jmp0 cb⟩
          else runLCM env false sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 cb)) region : CM Map (NextL S))
          >>= fun nexFol =>
        pastL env.cod nexFol p region >>= fun nexFol =>
        runLCM env false sup p (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) nexFol.th) region >>= fun nexSub =>
        copyL nexSub nexFol.laz : CM Map (NextL S)) gb = some (nex, g')) :
    JL K nex g' ∧ LiveC K goal g0 g' nex := by
  obtain ⟨nq, gc, h3, h⟩ := bind_some h
  obtain ⟨nq', gd, h4, h⟩ := bind_some h
  obtain ⟨np, ge, h5, h6⟩ := bind_some h
  have h3' : kdlFol q (runLCM (S := S) (Map := Map) env false sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 cb))
      region gb = some (nq, gc) := h3
  obtain ⟨J, L⟩ := kxl_tailN (s := ⟨subNed, HoonSet.empty⟩) env sup hp hq ihp ihq O1 O3 O4 h3' h4 h5 h6
  refine ⟨J, fun r hl => ?_⟩
  obtain ⟨hr, hg⟩ := L r hl
  exact O2 r hr hg

/-- The callee's need's registers after `+need-ord-alloc-regs`: distinct,
fresh, so undefined, no key and no goal register. -/
theorem kxl_needOrd {K : Nat → Nat → Prop} {goal : CGoalL S} {g0 g1 : Comp.Gen Map} {bNed : NeedOrd}
    {subNed : Need} (hI : IL K goal g0) (h : needOrdAllocRegs bNed g0 = some (subNed, g1)) :
    IL K goal g1 ∧ unpM g1 = unpM g0 ∧ Distinct subNed ∧
    ∀ y, NMem subNed y → y < g1.re ∧ ¬ Defd g1.blocks y ∧ HoonMap.get g1.cond y = Option.none ∧ ¬ GRegL goal y := by
  obtain ⟨⟨k, rfl⟩, hle, hds, hm⟩ := needOrdAllocRegs_spec bNed g0 _ subNed h
  refine ⟨il_re_up hI hle rfl rfl rfl rfl, rfl, hds, fun y hy => ?_⟩
  obtain ⟨m1, m2⟩ := hm y hy
  refine ⟨m2, fun hd => ?_, hI.cond_ge m1, fun hg => ?_⟩
  · have := defd_lt hI.regs hd; omega
  · have := (hI.greg_lt hg).1; omega

/-- **The arm of the direct call with `mono` `|`** (callL with a bell):
the drop, and the `%cal` / `%jmp` call block. -/
theorem kxl_liveRun_callL (env : CallEnv) [KxlFL S Map env] :
    ∀ sup p q b key, PlainD p → PlainD q → kxlLRLF S Map env sup p → kxlLRLF S Map env sup q →
      kxlLRLF S Map env sup (Nomm.n2 p q (some (b, key))) := by
  intro sup p q b key hp hq ihp ihq K goal region g0 g1 nex hI hG h
  simp only [runLCM, runLCG, runLCX, callLM] at h
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hd
    simp only [callL, hd, if_true] at h
    obtain ⟨nq, ga, h1, h⟩ := bind_some h
    obtain ⟨nq', gb, h2, h⟩ := bind_some h
    obtain ⟨np, gc, h3, h4⟩ := bind_some h
    have h1' : kdlFol q (runLCM (S := S) (Map := Map) env false sup q) (CGoalL.next (ofSure Sure.bunt) th) region g0 =
        some (nq, ga) := h1
    have hn : noneEquivalentL laz = true := ((Bool.and_eq_true _ _).mp hd).2
    obtain ⟨J, L⟩ := kxl_tailB env sup hp hq ihp ihq (kdm_il_bunt hI) h1' h2 h3 h4
    refine ⟨J, fun r hl => ?_⟩
    exact (L r hl).mono fun x y hxy => hxy.elim Or.inl fun hz => absurd hz (lazK_none hn)
  · obtain ⟨bNed, hm, h⟩ := callL_direct (fun laz th e => Bool.eq_false_iff.mpr fun h' => hd ⟨laz, th, e, h'⟩) h
    simp only [callPathL] at h
    obtain ⟨subNed, ga, h1, h⟩ := bind_some h
    obtain ⟨cb, gb, h2, h⟩ := bind_some h
    obtain ⟨Ia, Ua, Da, Na⟩ := kxl_needOrd hI h1
    have hv := cellKeyArgs_of hm h1
    have hO : IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) gb ∧
        (∀ r, ¬ NMem subNed r → GLiveKL (unpM gb) K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 cb)) r →
          GLiveKL (unpM ga) K goal r) ∧
        ∀ y, NMem subNed y → y < gb.re ∧ ¬ Defd gb.blocks y ∧ HoonMap.get gb.cond y = Option.none := by
      rcases key with _ | k <;> cases goal
      rotate_left
      · exact kxl_cb_done Ia (fun y hy => ⟨(Na y hy).1, (Na y hy).2.1, (Na y hy).2.2.1⟩) h2
      all_goals exact kxl_cb_kerf Ia Na hv h2
    obtain ⟨O1, O2, O4⟩ := hO
    exact kxl_calRest env sup hp hq ihp ihq _ region O1 (fun r hr hl => Ua ▸ O2 r hr hl) Da O4 h

/-! ## The targets -/

/-- **The liveness of every run of `runLCM env false` on `PlainD`**
(direct calls included), from the frame and the labels. -/
theorem liveRunF_plainD_of (env : CallEnv)
    (hFr : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env false sup nm))
    (hLb : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), HRL (Map := Map) (runLCM (S := S) env false sup nm)) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), kxlLRLF S Map env sup nm :=
  haveI : KxlFL S Map env := ⟨hFr, hLb⟩
  kxl_liveRun_plainOfL env ⟨(kxl_armsLL_of env splitSpecL intoSpecL).1, (kxl_armsLL_of env splitSpecL intoSpecL).2,
    kxl_liveRun_callL env⟩

section
variable [MapKeys Map]

/-- **The n-ary pass with calls on `PlainD` (direct calls included)**: `OptIn`, `ReadsIn` at the
argument count, which is that of the need. -/
theorem kxl_all (env : CallEnv)
    (hFr : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env false sup nm))
    (hLb : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), HRL (Map := Map) (runLCM (S := S) env false sup nm))
    {nm : Nomm} (hp : PlainD nm)
    (hsa : TopSAR S Map env nm) {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)}
    (hbake : ∀ ned, bake ned = (ned, [])) {c : Straight Map}
    (h : finishLFC (S := S) (Map := Map) env nm ord less bake = some c) :
    OptIn c.blocks ∧ Compiler.ReadsIn c.nargs c.blocks ∧ c.nargs = countArgs c.need := by
  unfold finishLFC at h
  obtain ⟨⟨nex, g1⟩, h1, hA⟩ := Option.bind_eq_some_iff.mp h
  simp only at hA
  split at hA
  · cases hA
  obtain ⟨⟨nedF, g2⟩, h2, hB⟩ := Option.bind_eq_some_iff.mp hA
  rw [hbake] at hB
  simp only [List.map_nil] at hB
  obtain ⟨⟨u3, g3⟩, h3, hC⟩ := Option.bind_eq_some_iff.mp hB
  obtain ⟨⟨u4, g4⟩, h4, hT⟩ := Option.bind_eq_some_iff.mp hC
  obtain ⟨J1, L1⟩ := liveRunF_plainD_of env hFr hLb nm hp Option.none _ _ _ _ _ _ il_gen0 trivial
    (by rw [runLCM_false]; exact h1)
  have I1 : IL (fun _ _ => False) (CGoalL.next nex.laz nex.th) g1 := J1
  have SA1 := hsa nex g1 h1
  have S1 := tn_sip I1 SA1
  obtain ⟨-, hap, hent⟩ := (I1.goal : GoalL g1 (CGoalL.next nex.laz nex.th))
  obtain ⟨⟨k2, e2⟩, l2, -, mF⟩ := needOrdAllocRegs_spec ord g1 g2 nedF h2
  subst e2
  have l2' : g1.re ≤ k2 := l2
  -- `+coerce-lazy`
  have I0 : CoI (fun _ : Map Blob => True) (fun k => 3 * k) 0 nedF k2
      ((nex.th.there, nex.laz) :: entries nex.laz) { g1 with re := k2 } := by
    refine ⟨sip_reg S1 l2', Nat.le_refl _, fun r hr => ⟨(mF r hr).2, fun d => ?_⟩, hap, fun e he => ?_⟩
    · have := S1.defd_lt d; have := (mF r hr).1; omega
    · obtain ⟨⟨b, hb, -⟩, ds, hr⟩ := hent e he
      exact ⟨⟨b, hb⟩, ds, fun r hm => ⟨by have := (hr r hm).1; omega,
        fun m => by have := (hr r hm).1; have := (mF r m).1; omega, (hr r hm).2⟩⟩
  obtain ⟨⟨I3, D3⟩, P, pP, kP, rP, -⟩ := coerceLazyL_prepI (S := S) (Map := Map)
    (fun rest g => CoI (fun _ : Map Blob => True) (fun k => 3 * k) 0 nedF k2 rest g ∧
      CoD g1.re ((nex.th.there, nex.laz) :: entries nex.laz) g1.blocks rest g)
    (fun _ _ _ _ _ _ hI hs => tn_step l2' hI hs) ⟨I0, fun e he => he, fun y d => Or.inl d⟩ h3
  -- the empty bake
  have hd3 : g3.drop = false := I3.1.drop
  obtain ⟨S4, b4, hb4, e4, -, -⟩ := sip_addOps I3.1 (opsOK_nil g3) h4
  have get4 : ∀ k, HoonMap.get g4.blocks k = HoonMap.get g3.blocks k := fun k => by
    rw [e4]
    by_cases e : k = nex.th.there
    · subst e; rw [get_put_self, hb4, pre_nil]
    · rw [get_put_ne e]
  have c4 : g4.cond = g1.cond := by
    obtain ⟨b4', -, e4'⟩ := addOps_spec h4 hd3
    have k3 : g3.cond = g1.cond := (kc_coerceLazyL nedF less _ _).keep { g1 with re := k2 } _ _ h3
    rw [e4']
    exact k3
  have pP4 : Prep P g1.blocks g4.blocks := fun k => by rw [get4 k]; exact pP k
  have dd4 : ∀ y, Defd g4.blocks y → Defd g3.blocks y := fun y d => by
    obtain ⟨o, b, hb, m⟩ := defd_iff.mp d
    exact defd_iff.mpr ⟨o, b, by rw [← get4]; exact hb, m⟩
  -- keys of `cond`
  have uD : ∀ x, Defd g4.blocks x → unproxy g4.cond x = x := fun x d => by
    rw [c4]
    apply unproxy_none
    cases e : HoonMap.get g1.cond x with
    | none => rfl
    | some v =>
      obtain ⟨k1, k2', k3, -, -⟩ := I1.cond x v e
      rcases D3.2 x (dd4 x d) with d1 | ⟨e', he', m⟩ | hx
      · exact absurd d1 k2'
      · exact absurd ⟨e', he', m⟩ k3
      · omega
  have uG : ∀ x, ((∃ e ∈ (nex.th.there, nex.laz) :: entries nex.laz, NMem e.2.sure.ned x) ∨ g1.re ≤ x) →
      unproxy g1.cond x = x := fun x hx => by
    apply unproxy_none
    cases e : HoonMap.get g1.cond x with
    | none => rfl
    | some v =>
      obtain ⟨k1, -, k3, -, -⟩ := I1.cond x v e
      rcases hx with hx | hx
      · exact absurd hx k3
      · omega
  -- the final pass
  rw [toStraightF_run _ _ _ (isRun_needOrdAllocRegs h2)] at hT
  obtain ⟨start, hst, hT⟩ := Option.bind_eq_some_iff.mp hT
  obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp hT
  rw [tu_proxRen] at hnew
  have D1 : Down g1.blocks := down_of_ats I1.ats
  have D4 : Down g4.blocks := downRk_prep pP4 (Down.rank D1)
  obtain ⟨-, R1, W1⟩ := stIn_of_ats I1.ats
  have args4 : ∀ k b j a, HoonMap.get g4.blocks k = some b → j ∈ getJmps b.fin → some a ∈ j.args →
      a ∈ blockDefs b := by
    intro k b j a hb hj ha
    obtain ⟨b0, hb0, rfl⟩ := get_prep pP4 hb
    exact mem_blockDefs_pre.mpr (Or.inl (SA1.args k b0 j a hb0 hj ha))
  have o1 : 1 ≤ nex.th.there := (D4 _ start hst).1
  have o0 : nex.th.there ≠ 0 := by omega
  have RD := rankDown_start (Down.rank D4) hst
  have gs8 := get_mapVals (renBlob (unproxy g4.cond)) (HoonMap.put (HoonMap.del g4.blocks nex.th.there) 0 start)
  have hnew8 : ∀ k b', HoonMap.get new k = some b' →
      ∃ b, HoonMap.get (mapVals (renBlob (unproxy g4.cond))
          (HoonMap.put (HoonMap.del g4.blocks nex.th.there) 0 start)) k = some b ∧
        keepBlock (mapVals (renBlob (unproxy g4.cond)) (HoonMap.put (HoonMap.del g4.blocks nex.th.there) 0 start))
          (renReg ((flattenNeed nedF).headD 0) (flattenNeed nedF).length) k b = some (some b') := by
    intro k b' hk
    obtain ⟨b, hb, hkb⟩ := renameBlocks_get hnew hk
    refine ⟨renBlob (unproxy g4.cond) b, by rw [gs8, hb]; rfl, ?_⟩
    rw [keepBlock_ren RD gs8]; exact hkb
  have hst8 : HoonMap.get (unpM g4) nex.th.there = some (renBlob (unproxy g4.cond) start) := by
    simp only [unpM]; rw [get_mapVals, hst]; rfl
  have hbs0 : HoonMap.get (mapVals (renBlob (unproxy g4.cond))
      (HoonMap.put (HoonMap.del g4.blocks nex.th.there) 0 start)) 0 = some (renBlob (unproxy g4.cond) start) := by
    rw [gs8]; simp [HoonMap.get_put]
  have hbso : HoonMap.get (mapVals (renBlob (unproxy g4.cond))
      (HoonMap.put (HoonMap.del g4.blocks nex.th.there) 0 start)) nex.th.there = Option.none := by
    rw [gs8]; simp [HoonMap.get_put, HoonMap.get_del, o0]
  have hbsk : ∀ k, k ≠ 0 → k ≠ nex.th.there →
      HoonMap.get (mapVals (renBlob (unproxy g4.cond)) (HoonMap.put (HoonMap.del g4.blocks nex.th.there) 0 start)) k =
        HoonMap.get (unpM g4) k := fun k k0 ko => by
    simp only [unpM]; rw [gs8, get_mapVals]; simp [HoonMap.get_put, HoonMap.get_del, k0, ko]
  have hdB : DownRk id (unpM g4) := Down.rank (tu_down D4 _)
  -- the liveness at the entry
  have PP : Prep (fun k => (P k).map (renPole (unproxy g1.cond))) (unpM g1) (unpM g4) := by
    unfold unpM; rw [c4]; exact prep_mapVals pP4 _
  have hl : ∀ r, Live (unpM g4) nex.th.there r → NMem nedF r := fun r hr =>
    live_entry_of_prep PP (K := fun x y => (fun _ _ => False) x y ∨ lazK nex.th.there nex.laz x y)
      (fun k r hk => by
        rcases hk with hk | ⟨e, he, rfl, hm⟩
        · exact hk.elim
        · rw [defsOf_ren]
          exact List.mem_map.mpr ⟨r, kP e he r hm, uG r (Or.inl ⟨e, he, hm⟩)⟩)
      (fun r hk => L1 r hk)
      (fun k y hy => by
        obtain ⟨x, rfl, hx⟩ := opsRF_ren_back _ hy
        have hx' := rP k x hx
        rw [uG x (Or.inr (mF x hx').1)]
        exact hx') hr
  have hin : ∀ r, NMem nedF r → ¬ Defd (unpM g4) r := fun r hr d =>
    (I3.2.2.1 r hr).2 (dd4 r (tu_defd uD d))
  refine ⟨optIn_renOutR hst8 hbs0 hbso hbsk (renReg_inj _ _) (renReg_surj _ _) hnew8 hdB
    (tu_nodup uD S4.nd) (tu_cross uD S4.cr) (tu_noTr S4.tr _) (tu_downPar uD D4 S4.cr args4) hl hin, ?_, rfl⟩
  obtain ⟨-, -, -, -, c5⟩ := stOut_ren hst8 hbs0 hbso hbsk (renReg_inj _ _) (renReg_surj _ _) hnew8
    (renameBlocks_ren RD gs8 hnew) hdB (tu_arity (arityOK_prep pP4 R1) _) (tu_twoNA (twoNA_prep pP4 W1) _) hl
  refine readsIn_of_live fun r' hlv _ => ?_
  obtain ⟨r, rfl, hr⟩ := c5 r' hlv
  have hf : flattenNeed nedF = List.range' g1.re (k2 - g1.re) := flatten_needOrdAllocRegs ord g1 _ nedF h2
  have hm := (mem_flatten nedF r).mpr hr
  rw [hf, List.mem_range'_1] at hm
  show renReg ((flattenNeed nedF).headD 0) (flattenNeed nedF).length r < countArgs (needToOrd nedF)
  rw [countArgs_flatten, hf, List.length_range']
  obtain ⟨n, hn⟩ : ∃ n, k2 - g1.re = n + 1 := ⟨k2 - g1.re - 1, by omega⟩
  rw [hn, List.range'_succ, List.headD_cons]
  unfold renReg
  split <;> (try split) <;> omega

/-- **`OptIn` of the n-ary code with direct calls on `PlainD`**, nothing
baked, from the frame, the labels and `TopSAR`. -/
theorem optIn_finishLFC_ofD (env : CallEnv)
    (hFr : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env false sup nm))
    (hLb : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), HRL (Map := Map) (runLCM (S := S) env false sup nm))
    {nm : Nomm} (hp : PlainD nm) (hsa : TopSAR S Map env nm) {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} (hbake : ∀ ned, bake ned = (ned, [])) {c : Straight Map}
    (h : finishLFC (S := S) (Map := Map) env nm ord less bake = some c) : OptIn c.blocks :=
  (kxl_all env hFr hLb hp hsa hbake h).1

/-- **`ReadsIn` of the n-ary code with direct calls on `PlainD`**, and its
argument count is that of its need. -/
theorem readsIn_finishLFC_ofD (env : CallEnv)
    (hFr : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env false sup nm))
    (hLb : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), HRL (Map := Map) (runLCM (S := S) env false sup nm))
    {nm : Nomm} (hp : PlainD nm) (hsa : TopSAR S Map env nm) {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} (hbake : ∀ ned, bake ned = (ned, [])) {c : Straight Map}
    (h : finishLFC (S := S) (Map := Map) env nm ord less bake = some c) :
    Compiler.ReadsIn c.nargs c.blocks ∧ c.nargs = countArgs c.need :=
  (kxl_all env hFr hLb hp hsa hbake h).2

end

end Raw
end SkaModel
end Formalization
