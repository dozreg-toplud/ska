import lemmas.Ska.CompGenClassD
import lemmas.Ska.CompGenClassC
import lemmas.Ska.CompMinkC
import lemmas.Ska.CompN10

/-!
# The general cons: the sure part (`sem`, `semB`, `nec`), the run composed

README Gaps 12.39, item 12.  At run time the cons's code is the copy's block
at `g3.bo` (it fills both parts' result needs from the merged ones), `p`'s
code from `np.th` to `nq.th`, `q`'s code from `nq.th` to the split's block at
`g0.bo` (it builds the goal's sure need from the halves), then `th`.

* `cs_minkEq_cons`: `+mink` of `C fp fq` (head a cell) is the pure
  evaluation of the cons when both parts' are.
* `cs_goal_cons`: the composition of the run at the level of `GoalSemCMD`:
  the copy's step, `p`'s `GoalSemCMD` at its tone, `q`'s at every state and
  registers `p` may leave (its input need `pair ned dp`, so `p`'s witness
  survives `q`), the split's block: the whole's `GoalSemCMD` with
  `consWit` at the cons's tone.  Both `SemG` and `SemGW` of the cons reduce
  to it.
* `nec_consG`: `nec` of the cons from the parts' `nec`.

B9: a part may call.  The run is composed at the parts' tones (`ConsT`,
`MinkCC`'s cases), not at their pure values, and a part's `+mink` is asked
to be its pure value only where the other part's need can fail: `q`'s
where `p`'s half can fail (the code crashes there before `q` runs), `p`'s
where `q`'s result does not fit (`nec`).  A calling `p` over a parked `q`
(its result fits every subject) needs neither.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A nomm is the binary product `K` of two parts**: its pure value is
`K` of theirs, the first part's first (the cons: the pair of head and tail;
`[10 [a v] q]`: the edit of `q`'s value by `v`'s). -/
def PureK (K : Noun → Noun → Option Noun) (nm p q : Nomm) : Prop :=
  ∀ s, pureEval nm s = (pureEval p s).bind fun x => (pureEval q s).bind fun y => K x y

theorem pureK_cons (p q : Nomm) : PureK consK (Nomm.cons p q) p q := fun _ => rfl

theorem pureK_ten {a : Nat} (ha : a ≠ 0) (v q : Nomm) : PureK (editK a) (Nomm.n10 a v q) q v := fun s =>
  pureEval_n10 ha v q s

/-- **`+mink` of a binary product** (a cons whose head is a cell, an edit)
is the pure evaluation of the nomm when both parts' `+mink` are theirs. -/
theorem cs_minkEq_cons {lib : Lib} {P : Noun → Prop} {K : Noun → Noun → Option Noun} {f fp fq : Noun}
    {nm p q : Nomm} (hpe : PureK K nm p q) (M : MinkCC lib P K f fp fq)
    (Mp : MinkEq lib P fp p) (Mq : MinkEq lib P fq q) : MinkEq lib P f nm := by
  intro s hs gul tm r
  constructor
  · rintro ⟨n, hm⟩
    obtain ⟨n', _, rh, eh, H⟩ := M.fwd hs hm
    have e1 := (Mp s hs gul tm rh).mp ⟨n', eh⟩
    rcases H with ⟨hne, rfl⟩ | ⟨x, rfl, rt, et, H2⟩
    · cases hp : pureEval p s with
      | none => rw [e1, hp, hpe, hp]; rfl
      | some x => rw [hp] at e1; exact absurd e1 (hne x)
    · have hp : pureEval p s = some x := by
        cases hp : pureEval p s with
        | none => rw [hp] at e1; cases e1
        | some x' => rw [hp] at e1; cases e1; rfl
      have e2 := (Mq s hs gul tm rt).mp ⟨n', et⟩
      rcases H2 with ⟨hne, rfl⟩ | ⟨y, rfl, rfl⟩
      · cases hq : pureEval q s with
        | none => rw [e2, hq, hpe, hp, hq]; rfl
        | some y => rw [hq] at e2; exact absurd e2 (hne y)
      · have hq : pureEval q s = some y := by
          cases hq : pureEval q s with
          | none => rw [hq] at e2; cases e2
          | some y' => rw [hq] at e2; cases e2; rfl
        rw [hpe, hp, hq]; rfl
  · rintro rfl
    have B := M.bwd hs ((Mp s hs gul tm _).mpr rfl)
    cases hp : pureEval p s with
    | none =>
      rw [hp] at B
      have e : toneOf tm (pureEval nm s) = toneOf tm none := by rw [hpe, hp]; rfl
      rw [e]; exact B.1 (fun _ h => by cases h)
    | some x =>
      rw [hp] at B
      have B2 := B.2 x _ rfl ((Mq s hs gul tm _).mpr rfl)
      cases hq : pureEval q s with
      | none =>
        rw [hq] at B2
        have e : toneOf tm (pureEval nm s) = toneOf tm none := by rw [hpe, hp, hq]; rfl
        rw [e]; exact B2.1 (fun _ h => by cases h)
      | some y =>
        rw [hq] at B2
        have e : toneOf tm (pureEval nm s) = toneOf tm (K x y) := by rw [hpe, hp, hq]; rfl
        rw [e]; exact B2.2 y _ rfl rfl

section Run
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {Inv : σ → Prop}
  {ν : σ → Needs}

theorem cs_returns_move {st st1 : σ} {regs regs1 : Map (Option Noun)} {t : Trace} {je j1 : Jmp} {r : Tone}
    (h : ReturnsC lib O c gul Inv ν st1 regs1 t j1 r) (hle : ν st ≤ ν st1)
    (hj : goJ lib O c gul st regs t je = goJ lib O c gul st1 regs1 t j1) :
    ReturnsC lib O c gul Inv ν st regs t je r := by
  obtain ⟨ton, st', hI', hle', hg, hrel⟩ := h
  exact ⟨ton, st', hI', Needs.le_trans hle hle', by rw [hj]; exact hg, hrel⟩

/-- **The tone of a binary product from its parts' tones** (`MinkCC`'s
cases, B9): the first part's when it has no product; else, for a tone `rt`
of the second part (`RT`), `rt` when it has no product, else `K` of the
two products. -/
def ConsT (tm : Trace) (K : Noun → Noun → Option Noun) (RT : Tone → Prop) (rh r : Tone) : Prop :=
  ((∀ q, rh ≠ Tone.zero q) ∧ r = rh) ∨ ∃ x, rh = Tone.zero x ∧ ∃ rt, RT rt ∧
    (((∀ q, rt ≠ Tone.zero q) ∧ r = rt) ∨ ∃ y, rt = Tone.zero y ∧ r = toneOf tm (K x y))

/-- `ConsT` is a function of the first part's tone when `RT` has one tone. -/
theorem consT_unique {tm : Trace} {K : Noun → Noun → Option Noun} {RT : Tone → Prop} {rh r r' : Tone}
    (hu : ∀ a b, RT a → RT b → a = b) (h : ConsT tm K RT rh r) (h' : ConsT tm K RT rh r') : r = r' := by
  rcases h with ⟨hn, rfl⟩ | ⟨x, rfl, rt, hr, H⟩
  · rcases h' with ⟨_, rfl⟩ | ⟨x, rfl, _⟩
    · rfl
    · exact absurd rfl (hn x)
  · rcases h' with ⟨hn, _⟩ | ⟨x', ex, rt', hr', H'⟩
    · exact absurd rfl (hn x)
    · cases ex
      cases hu _ _ hr hr'
      rcases H with ⟨hn, rfl⟩ | ⟨y, rfl, rfl⟩ <;> rcases H' with ⟨hn', rfl⟩ | ⟨y', ey, rfl⟩
      · rfl
      · exact absurd ey (hn y')
      · exact absurd rfl (hn' y)
      · cases ey; rfl

/-- **`+mink` of a binary product from its parts' `Mink`** (`MinkCC.bwd`). -/
theorem MinkCC.bwdT {lib : Lib} {P : Noun → Prop} {K : Noun → Noun → Option Noun} {f fh ft : Noun}
    (M : MinkCC lib P K f fh ft) {s gul : Noun} {tm : Trace} {rh r : Tone} (hs : P s) (mh : Mink lib gul tm s fh rh)
    (h : ConsT tm K (Mink lib gul tm s ft) rh r) : Mink lib gul tm s f r := by
  have B := M.bwd hs mh
  rcases h with ⟨hn, rfl⟩ | ⟨x, rfl, rt, mt, H⟩
  · exact B.1 hn
  · have B2 := B.2 x rt rfl mt
    rcases H with ⟨hn, rfl⟩ | ⟨y, rfl, rfl⟩
    · exact B2.1 hn
    · exact B2.2 y _ rfl rfl

/-- **The run of a binary product, composed** (see the header), at the
parts' tones (B9: a part may call): the first part's tone `rh` when it has
no product; else the second part's (a tone of `RT`) when it has none; else
the product `K` of the parts' values; where `K` has no value the first
part's value does not fit its half (`Snone`).  Where the first part's value
does not fit its half the code crashes, so `RT` must have a tone that is a
crash or a product there (`hNF`: the second part does not call there, or
the half asks nothing).

B11: the split's block may read a half `Hs` other than the first part's goal
`Hsure` (`hsH`: `Hs` fits less): when the first part's half is parked
behind a block `jo` that the second part jumps to (`+past`, `pastL_hinted`),
`Hsure` is `bunt` and the parked block fills `Hs` after the second part ran,
from `ned`, the first part's witness `dp` and its value (`Srun`, given them),
or crashes where the value does not fit `Hs`; the fill may use registers from
`lo2` on that are not `ned`'s or `dp`'s.  Without parking `Hs = Hsure` and
`Srun` is the split's block alone. -/
theorem cs_goal_cons {st : σ} {regs regs1 : Map (Option Noun)} {t tm : Trace} {je jp jq jo th : Jmp}
    {K : Noun → Noun → Option Noun} {RT : Tone → Prop} {rh : Tone}
    {s s0 : Noun} {ned : Need} {Lsure Hsure Hs Tsure Qsure : Sure S}
    {Qp Qq : Wit} {lo0 loS lo2 : Nat} {KK : Nat → Prop}
    (hj : goJ lib O c gul st regs t je = goJ lib O c gul st regs1 t jp)
    (hQ1 : HoldsS Qsure regs1 s) (hn1 : HoldsN ned regs1 s0)
    (hk1 : ∀ x, KK x → SkaModel.read x regs1 = SkaModel.read x regs)
    (HP : GoalSemCMD lib O c gul Inv ν (fun x => (x < lo2 ∨ NMem ned x) ∧ ¬ NMem Hsure.ned x) st regs1 t tm jp
      Hsure jq (Qp s) rh)
    (HQ : ∀ x (st1 : σ) (regs2 : Map (Option Noun)) dp wp, rh = Tone.zero x → Inv st1 → ν st ≤ ν st1 →
      Qp s x dp wp → HoldsS Qsure regs2 s → HoldsN (Need.pair ned dp) regs2 (C s0 wp) →
      goJ lib O c gul st regs1 t jp = goJ lib O c gul st1 regs2 t jq →
      ∃ rt, RT rt ∧ GoalSemCMD lib O c gul Inv ν (fun x => (x < loS ∨ NMem (Need.pair ned dp) x) ∧
        ¬ NMem Tsure.ned x) st1 regs2 t tm jq Tsure jo (Qq s) rt)
    (hNF : ∀ x, rh = Tone.zero x → ¬ FitsS Hsure x → ∃ rt, RT rt ∧ (rt = Tone.two tm ∨ ∃ y, rt = Tone.zero y))
    (hsH : ∀ x, FitsS Hs x → FitsS Hsure x)
    (Sfit : ∀ x y z, K x y = some z → (FitsS Lsure z ↔ FitsS Hs x ∧ FitsS Tsure y))
    (Snone : ∀ x y, K x y = none → ¬ FitsS Hs x)
    (Srun : ∀ (st' : σ) (R : Map (Option Noun)) (x y : Noun) (dp : Need) (wp : Noun), Qp s x dp wp →
      FitsS Hsure x → HoldsN Hsure.ned R x → HoldsN Tsure.ned R y → HoldsN ned R s0 → HoldsN dp R wp →
      Inv st' → ν st ≤ ν st' →
      (∀ z, K x y = some z → FitsS Hs x →
        ∃ R', goJ lib O c gul st' R t jo = goJ lib O c gul st' R' t th ∧ HoldsN Lsure.ned R' z ∧
          ∀ z, ¬ NMem Lsure.ned z → (z < lo0 ∨ loS ≤ z) → (z < lo2 ∨ NMem ned z ∨ NMem dp z) →
            SkaModel.read z R' = SkaModel.read z R) ∧
      (¬ FitsS Hs x → ReturnsC lib O c gul Inv ν st' R t jo (Tone.two tm)))
    (hQK : ∀ x, NMem Qsure.ned x → x < lo2 ∧ ¬ NMem Hsure.ned x)
    (hHK : ∀ x, NMem Hsure.ned x → x < loS ∧ ¬ NMem Tsure.ned x)
    (hNH : ∀ x, NMem ned x → ¬ NMem Hsure.ned x)
    (hNT : ∀ x, NMem ned x → ¬ NMem Tsure.ned x)
    (hdp : ∀ v d w x, Qp s v d w → NMem d x → ¬ NMem Tsure.ned x ∧ ¬ NMem Lsure.ned x ∧ loS ≤ x)
    (hdq : ∀ v d w x, Qq s v d w → NMem d x → ¬ NMem Lsure.ned x ∧ loS ≤ x ∧ x < lo2)
    (hK : ∀ x, KK x → ((x < lo2 ∨ NMem ned x) ∧ ¬ NMem Hsure.ned x) ∧ (x < loS ∨ NMem ned x) ∧
      ¬ NMem Tsure.ned x ∧ ¬ NMem Lsure.ned x ∧ (x < lo0 ∨ loS ≤ x)) :
    ∃ r, ConsT tm K RT rh r ∧
      GoalSemCMD lib O c gul Inv ν KK st regs t tm je Lsure th (consWit K Qp Qq s) r := by
  cases rh with
  | one b =>
    exact ⟨_, Or.inl ⟨fun _ e => (by cases e), rfl⟩,
      cs_returns_move (HP : ReturnsC lib O c gul Inv ν st regs1 t jp (Tone.one b)) (Needs.le_refl _) hj⟩
  | two t' =>
    exact ⟨_, Or.inl ⟨fun _ e => (by cases e), rfl⟩,
      cs_returns_move (HP : ReturnsC lib O c gul Inv ν st regs1 t jp (Tone.two t')) (Needs.le_refl _) hj⟩
  | zero x =>
    have HP' : GoalSemCMD lib O c gul Inv ν (fun x => (x < lo2 ∨ NMem ned x) ∧ ¬ NMem Hsure.ned x) st regs1 t tm
        jp Hsure jq (Qp s) (Tone.zero x) := HP
    -- the product `K x y` at a crash `R1` of the first part's fit
    have prodBad : ∀ y, ¬ FitsS Hsure x → ReturnsC lib O c gul Inv ν st regs t je (Tone.two tm) →
        GoalSemCMD lib O c gul Inv ν KK st regs t tm je Lsure th (consWit K Qp Qq s) (toneOf tm (K x y)) :=
      fun y fx R1 => by
        cases hk : K x y with
        | none => exact R1
        | some z => exact ⟨fun fL => absurd (hsH x ((Sfit x y z hk).mp fL).1) fx, fun _ => R1⟩
    by_cases fx : FitsS Hsure x
    · obtain ⟨st1, regs2, dp, wp, hI1, hle1, hq1, hH2, hD2, hk2, hj2⟩ := HP'.1 fx
      have hQ2 : HoldsS Qsure regs2 s :=
        ⟨HoldsN.agree _ (fun z hz => hk2 z ⟨Or.inl (hQK z hz).1, (hQK z hz).2⟩) hQ1.1, hQ1.2⟩
      have hn2 : HoldsN ned regs2 s0 := HoldsN.agree _ (fun z hz => hk2 z ⟨Or.inr hz, hNH z hz⟩) hn1
      obtain ⟨rt, hrt, HQ'⟩ := HQ x st1 regs2 dp wp rfl hI1 hle1 hq1 hQ2 ⟨hn2, hD2⟩ hj2
      cases rt with
      | one b =>
        exact ⟨_, Or.inr ⟨x, rfl, _, hrt, Or.inl ⟨fun _ e => (by cases e), rfl⟩⟩,
          cs_returns_move (HQ' : ReturnsC lib O c gul Inv ν st1 regs2 t jq (Tone.one b)) hle1 (hj.trans hj2)⟩
      | two t' =>
        exact ⟨_, Or.inr ⟨x, rfl, _, hrt, Or.inl ⟨fun _ e => (by cases e), rfl⟩⟩,
          cs_returns_move (HQ' : ReturnsC lib O c gul Inv ν st1 regs2 t jq (Tone.two t')) hle1 (hj.trans hj2)⟩
      | zero y =>
        refine ⟨_, Or.inr ⟨x, rfl, _, hrt, Or.inr ⟨y, rfl, rfl⟩⟩, ?_⟩
        have HQ'' : GoalSemCMD lib O c gul Inv ν (fun x => (x < loS ∨ NMem (Need.pair ned dp) x) ∧
            ¬ NMem Tsure.ned x) st1 regs2 t tm jq Tsure jo (Qq s) (Tone.zero y) := HQ'
        -- after the second part: the registers the split's block reads
        have after : FitsS Tsure y → ∃ (st2 : σ) (regs3 : Map (Option Noun)) (dq : Need) (wq : Noun),
            Inv st2 ∧ ν st1 ≤ ν st2 ∧ Qq s y dq wq ∧ HoldsN Tsure.ned regs3 y ∧ HoldsN dq regs3 wq ∧
            (∀ x, ((x < loS ∨ NMem (Need.pair ned dp) x) ∧ ¬ NMem Tsure.ned x) →
              SkaModel.read x regs3 = SkaModel.read x regs2) ∧
            goJ lib O c gul st1 regs2 t jq = goJ lib O c gul st2 regs3 t jo ∧
            HoldsN Hsure.ned regs3 x ∧ HoldsN dp regs3 wp ∧ HoldsN ned regs3 s0 := fun fy => by
          obtain ⟨st2, regs3, dq, wq, hI2, hle2, hq2, hT3, hD3, hk3, hj3⟩ := HQ''.1 fy
          exact ⟨st2, regs3, dq, wq, hI2, hle2, hq2, hT3, hD3, hk3, hj3,
            HoldsN.agree _ (fun z hz => hk3 z ⟨Or.inl (hHK z hz).1, (hHK z hz).2⟩) hH2,
            HoldsN.agree _ (fun z hz => hk3 z ⟨Or.inr (Or.inr hz), (hdp _ _ _ z hq1 hz).1⟩) hD2,
            HoldsN.agree _ (fun z hz => hk3 z ⟨Or.inr (Or.inl hz), hNT z hz⟩) hn2⟩
        -- where the split's half does not fit: the parked block crashes after the second part
        have bad : ¬ FitsS Hs x → ReturnsC lib O c gul Inv ν st regs t je (Tone.two tm) := fun nh => by
          by_cases fy : FitsS Tsure y
          · obtain ⟨st2, regs3, dq, wq, hI2, hle2, hq2, hT3, hD3, hk3, hj3, hH3, hDp3, hn3⟩ := after fy
            exact cs_returns_move
              ((Srun st2 regs3 x y dp wp hq1 fx hH3 hT3 hn3 hDp3 hI2 (Needs.le_trans hle1 hle2)).2 nh)
              (Needs.le_trans hle1 hle2) (hj.trans (hj2.trans hj3))
          · exact cs_returns_move (HQ''.2 fy) hle1 (hj.trans hj2)
        cases hk : K x y with
        | none => exact bad (Snone x y hk)
        | some z =>
          refine ⟨fun fL => ?_, fun nfL => ?_⟩
          · obtain ⟨fh, fy⟩ := (Sfit x y z hk).mp fL
            obtain ⟨st2, regs3, dq, wq, hI2, hle2, hq2, hT3, hD3, hk3, hj3, hH3, hDp3, hn3⟩ := after fy
            obtain ⟨R4, e4, hL4, k4⟩ :=
              (Srun st2 regs3 x y dp wp hq1 fx hH3 hT3 hn3 hDp3 hI2 (Needs.le_trans hle1 hle2)).1 z hk fh
            refine ⟨st2, R4, Need.pair dp dq, C wp wq, hI2, Needs.le_trans hle1 hle2,
              ⟨x, y, dp, wp, dq, wq, hq1, hq2, hk, rfl, rfl⟩, hL4,
              ⟨HoldsN.agree _ (fun z hz => k4 z (hdp _ _ _ z hq1 hz).2.1 (Or.inr (hdp _ _ _ z hq1 hz).2.2)
                  (Or.inr (Or.inr hz))) hDp3,
               HoldsN.agree _ (fun z hz => k4 z (hdq _ _ _ z hq2 hz).1 (Or.inr (hdq _ _ _ z hq2 hz).2.1)
                  (Or.inl (hdq _ _ _ z hq2 hz).2.2)) hD3⟩, fun z hz => ?_, ?_⟩
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hK z hz
              rw [k4 z h4 h5 (h1.1.imp id Or.inl), hk3 z ⟨h2.imp id Or.inl, h3⟩, hk2 z h1, hk1 z hz]
            · rw [hj, hj2, hj3, e4]
          · by_cases fy : FitsS Tsure y
            · exact bad (fun fh => nfL ((Sfit x y z hk).mpr ⟨fh, fy⟩))
            · exact cs_returns_move (HQ''.2 fy) hle1 (hj.trans hj2)
    · have R1 := cs_returns_move (HP'.2 fx) (Needs.le_refl _) hj
      obtain ⟨rt, hrt, e⟩ := hNF x rfl fx
      rcases e with rfl | ⟨y, rfl⟩
      · exact ⟨_, Or.inr ⟨x, rfl, _, hrt, Or.inl ⟨fun _ e => (by cases e), rfl⟩⟩, R1⟩
      · exact ⟨_, Or.inr ⟨x, rfl, _, hrt, Or.inr ⟨y, rfl, rfl⟩⟩, prodBad y fx R1⟩

end Run

/-- **A part's `nec` on a pure part**: its value fails or does not fit. -/
theorem cs_nec_pure {lib : Lib} {P : Noun → Prop} {f : Noun} {nm : Nomm} (M : MinkEq lib P f nm) {s : Noun}
    (hs : P s) {sur : Sure S} {j : Jmp} (h : NecC lib f (CGoal.next sur j) s) :
    pureEval nm s = none ∨ ∃ x, pureEval nm s = some x ∧ ¬ FitsS sur x := by
  obtain ⟨r, hm, hb⟩ := h.2 (A 0) []
  rw [(M s hs (A 0) [] r).mp hm] at hb
  cases hp : pureEval nm s with
  | none => exact Or.inl rfl
  | some x =>
    rw [hp] at hb
    rcases hb with e | ⟨p', e, hn⟩
    · cases e
    · cases e; exact Or.inr ⟨x, rfl, hn⟩

/-- **`nec` of the cons** from the parts' `nec`: the merged sure need fits
iff both parts' do (the copy), the goal's iff both halves do (the split).
B9: a part may call.  Its `+mink` is asked to be its pure value only where
the other part's need can fail: the first part's where the second's result
does not fit (`Mp`), the second part's where the first's half can fail
(`Mq`); so a calling first part needs a second part whose result asks
nothing (parked), and a calling second part a first half that asks
nothing. -/
theorem nec_consG {lib : Lib} {P : Noun → Prop} {K : Noun → Noun → Option Noun} {f fp fq : Noun} {p q : Nomm}
    (M : MinkCC lib P K f fp fq) {Msure Psure Qsure Lsure Hsure Hs Tsure : Sure S}
    (Mp : MinkEq lib (fun s => P s ∧ ¬ FitsS Qsure s) fp p)
    (Mq : MinkEq lib (fun s => P s ∧ ∃ x, ¬ FitsS Hsure x) fq q) {th jp jq : Jmp}
    (Np : ∀ s, P s → ¬ FitsS Psure s → NecC lib fp (CGoal.next Hsure jp) s)
    (Nq : ∀ s, P s → ¬ FitsS Qsure s → NecC lib fq (CGoal.next Tsure jq) s)
    (Cfit : ∀ z, FitsS Msure z ↔ FitsS Psure z ∧ FitsS Qsure z) (hsH : ∀ x, FitsS Hs x → FitsS Hsure x)
    (Sfit : ∀ x y z, K x y = some z → (FitsS Lsure z ↔ FitsS Hs x ∧ FitsS Tsure y)) :
    ∀ s, P s → ¬ FitsS Msure s → NecC lib f (CGoal.next Lsure th) s := by
  intro s hs hnf
  have prod : ∀ tm x y, (¬ FitsS Hs x ∨ ¬ FitsS Tsure y) →
      BadC (CGoal.next Lsure th) tm (toneOf tm (K x y)) := fun tm x y h => by
    cases hk : K x y with
    | none => exact Or.inl rfl
    | some z => exact Or.inr ⟨z, rfl, fun fz => h.elim (· ((Sfit x y z hk).mp fz).1) (· ((Sfit x y z hk).mp fz).2)⟩
  by_cases h1 : FitsS Psure s
  · -- the second part's result need fails: the first part is pure there
    have h2 : ¬ FitsS Qsure s := fun h2 => hnf ((Cfit s).mpr ⟨h1, h2⟩)
    have N := Nq s hs h2
    refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
    · obtain ⟨n', _, rh, eh, H⟩ := M.fwd hs hm
      have e := (Mp s ⟨hs, h2⟩ gul tm rh).mp ⟨n', eh⟩
      cases hp : pureEval p s with
      | none =>
        rw [hp] at e; simp only [toneOf] at e; subst e
        rcases H with ⟨_, rfl⟩ | ⟨x, e, _⟩
        · exact Or.inl rfl
        · cases e
      | some x =>
        rw [hp] at e; simp only [toneOf] at e; subst e
        rcases H with ⟨hn, _⟩ | ⟨x', ex, rt, et, H2⟩
        · exact absurd rfl (hn x)
        · cases ex
          rcases N.1 gul n' tm rt et with rfl | ⟨y, rfl, ny⟩
          · rcases H2 with ⟨_, rfl⟩ | ⟨y, e, _⟩
            · exact Or.inl rfl
            · cases e
          · rcases H2 with ⟨hn, _⟩ | ⟨y', ey, rfl⟩
            · exact absurd rfl (hn y)
            · cases ey; exact prod tm _ _ (Or.inr ny)
    · have MB := M.bwd hs ((Mp s ⟨hs, h2⟩ gul tm _).mpr rfl)
      cases hp : pureEval p s with
      | none =>
        rw [hp] at MB; simp only [toneOf] at MB
        exact ⟨_, MB.1 (fun _ e => by cases e), Or.inl rfl⟩
      | some x =>
        rw [hp] at MB; simp only [toneOf] at MB
        obtain ⟨rt, mt, B⟩ := N.2 gul tm
        have B2 := MB.2 x rt rfl mt
        rcases B with rfl | ⟨y, rfl, ny⟩
        · exact ⟨_, B2.1 (fun _ e => by cases e), Or.inl rfl⟩
        · exact ⟨_, B2.2 y _ rfl rfl, prod tm x y (Or.inr ny)⟩
  · -- the first part's result need fails: the second part is pure where the first's half fails
    have N := Np s hs h1
    refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
    · obtain ⟨n', _, rh, eh, H⟩ := M.fwd hs hm
      rcases N.1 gul n' tm rh eh with rfl | ⟨x, rfl, nx⟩
      · rcases H with ⟨_, rfl⟩ | ⟨x, e, _⟩
        · exact Or.inl rfl
        · cases e
      · rcases H with ⟨hn, _⟩ | ⟨x', ex, rt, et, H2⟩
        · exact absurd rfl (hn x)
        · cases ex
          have e := (Mq s ⟨hs, _, nx⟩ gul tm rt).mp ⟨n', et⟩
          rcases H2 with ⟨hn, rfl⟩ | ⟨y, rfl, rfl⟩
          · cases hq : pureEval q s with
            | none => rw [hq] at e; simp only [toneOf] at e; subst e; exact Or.inl rfl
            | some y => rw [hq] at e; simp only [toneOf] at e; exact absurd e (hn y)
          · exact prod tm _ y (Or.inl fun h => nx (hsH _ h))
    · obtain ⟨rh, mh, B⟩ := N.2 gul tm
      have MB := M.bwd hs mh
      rcases B with rfl | ⟨x, rfl, nx⟩
      · exact ⟨_, MB.1 (fun _ e => by cases e), Or.inl rfl⟩
      · have B2 := MB.2 x _ rfl ((Mq s ⟨hs, x, nx⟩ gul tm _).mpr rfl)
        cases hq : pureEval q s with
        | none =>
          rw [hq] at B2; simp only [toneOf] at B2
          exact ⟨_, B2.1 (fun _ e => by cases e), Or.inl rfl⟩
        | some y =>
          rw [hq] at B2; simp only [toneOf] at B2
          exact ⟨_, B2.2 y _ rfl rfl, prod tm x y (Or.inl fun h => nx (hsH _ h))⟩

/-- **What the assembly of the cons's sure part reads**, besides the parts'
`RunOKGen`: the copy's root block (from the merged sure need it fills both
parts' sure needs and hops to `np.th`), the split's root block (it builds
`L.sure` from the halves and hops to `th`), the parts' agreement from the
whole's (`q`'s at the input need `pair ned dp`, so `p`'s witness survives
`q`), and where the registers lie. -/
structure ConsSemPre (lib : Lib) (K : Noun → Noun → Option Noun) (L : Lazy S) (th jq : Jmp) (hed : Lazy S) (hs : Sure S)
    (tel : Lazy S) (g0 gS g2 g3 g1 : Gen Map)
    (nq np nex : NextL S) : Prop where
  copy : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
    ∀ (c : Straight Map), (∀ o, g0.bo ≤ o → o < g1.bo → o ∉ (entries nex.laz).map Prod.fst →
      HoonMap.get c.blocks o = (HoonMap.get g1.blocks o).map (unproxyBlob cf)) →
    ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace) (regs : Map (Option Noun)) (s : Noun),
      HoldsS nex.laz.sure regs s →
      ∃ regs1, goJ lib O c gul st regs t nex.th = goJ lib O c gul st regs1 t np.th ∧
        HoldsS np.laz.sure regs1 s ∧ HoldsS nq.laz.sure regs1 s ∧
        ∀ y, ¬ NMem np.laz.sure.ned y → ¬ NMem nq.laz.sure.ned y → SkaModel.read y regs1 = SkaModel.read y regs
  split : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
    ∀ (c : Straight Map), (∀ o, g0.bo ≤ o → o < g1.bo → o ∉ (entries nex.laz).map Prod.fst →
      HoonMap.get c.blocks o = (HoonMap.get g1.blocks o).map (unproxyBlob cf)) →
    ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st' : σ) (t : Trace) (R : Map (Option Noun)) (x y z : Noun),
      K x y = some z → HoldsN hs.ned R x → HoldsN tel.sure.ned R y →
      ∃ R', goJ lib O c gul st' R t jq = goJ lib O c gul st' R' t th ∧ HoldsN L.sure.ned R' z ∧
        ∀ z, ¬ NMem L.sure.ned z → (z < g0.re ∨ gS.re ≤ z) → SkaModel.read z R' = SkaModel.read z R
  sfit : ∀ x y z, K x y = some z → (FitsS L.sure z ↔ FitsS hs x ∧ FitsS tel.sure y)
  snone : ∀ x y, K x y = none → ¬ FitsS hs x
  sH : ∀ x, FitsS hs x → FitsS hed.sure x
  hks : ∀ x, NMem hs.ned x → (NMem L.sure.ned x ∨ (g0.re ≤ x ∧ x < gS.re)) ∧ ¬ NMem tel.sure.ned x
  cfit : ∀ z, FitsS nex.laz.sure z ↔ FitsS np.laz.sure z ∧ FitsS nq.laz.sure z
  agP : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
    ∀ (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul : Noun) (s0 s : Noun),
      NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned →
      (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 nex.laz s0 s) →
      ∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g2 g3 np.laz s0 s
  agQ : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
    ∀ (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul : Noun) (s0 s : Noun) (dp : Need) (wp : Noun),
      NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned → (∀ x, NMem dp x → g2.re ≤ x ∧ x < g3.re) →
      (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 nex.laz s0 s) →
      ∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf (Need.pair ned dp) gS g2 nq.laz (C s0 wp) s
  viewP : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
    ∀ (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul s0 s : Noun),
      NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned →
      (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 nex.laz s0 s) →
    ∀ o, g0.bo ≤ o → o < g3.bo → o ∉ (entries nq.laz).map Prod.fst →
    ∀ (st' : σ) (t' : Trace), EntView lib O c gul st' t' cf ned g3 np.laz o s0 s
  re0 : g0.re ≤ gS.re
  c3 : ∀ k, k < g3.re → HoonMap.get g1.cond k = HoonMap.get g3.cond k
  c2 : ∀ k, k < g2.re → HoonMap.get g1.cond k = HoonMap.get g2.cond k
  reS : gS.re ≤ g2.re
  re2 : g2.re ≤ g3.re
  re3 : g3.re ≤ g1.re
  qk : ∀ x, NMem nq.laz.sure.ned x → x < g2.re ∧ ¬ NMem hed.sure.ned x
  hk : ∀ x, NMem hed.sure.ned x → x < gS.re ∧ ¬ NMem tel.sure.ned x
  tlo : ∀ x, NMem tel.sure.ned x → x < gS.re
  llo : ∀ x, NMem L.sure.ned x → x < gS.re
  lt1 : ∀ x, (NMem np.laz.sure.ned x ∨ NMem nq.laz.sure.ned x ∨ NMem hed.sure.ned x ∨ NMem tel.sure.ned x) →
    x < g1.re
  orig : ∀ x, x < g0.re →
    (NMem np.laz.sure.ned x ∨ NMem nq.laz.sure.ned x ∨ NMem hed.sure.ned x ∨ NMem tel.sure.ned x) →
    NMem L.sure.ned x

section Asm
variable {lib : Lib} {N : Needs} {P : Noun → Prop} {K : Noun → Noun → Option Noun} {f fp fq : Noun} {nm p q : Nomm}
  {L hed tel : Lazy S} {hs : Sure S} {th jq jo : Jmp}
  {g0 gS g2 g3 g1 : Gen Map} {nq np nex : NextL S} {Qp Qq : Wit}

theorem cs_hc {cf : Map (Nat × List Nat)} {g : Gen Map} (hcf : ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k)
    (hle : g.re ≤ g1.re) (hc : ∀ k, k < g.re → HoonMap.get g1.cond k = HoonMap.get g.cond k) :
    ∀ k, k < g.re → HoonMap.get cf k = HoonMap.get g.cond k := fun k hk => by
  rw [hcf k (by omega), hc k hk]

/-- A register of `ned` is in none of the parts' sure needs.  (The cons
does not yet let a fill read its sure registers: `NedOK.two`.) -/
theorem cs_ned (X : ConsSemPre (Map := Map) lib K L th jq hed hs tel g0 gS g2 g3 g1 nq np nex) {ned : Need}
    (hned : NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned) (x : Nat) (hx : NMem ned x)
    (m : NMem np.laz.sure.ned x ∨ NMem nq.laz.sure.ned x ∨ NMem hed.sure.ned x ∨ NMem tel.sure.ned x) : False := by
  rcases hned.two hx with h | h
  · have := X.lt1 x m; omega
  · exact h.2 (Or.inl (X.orig x h.1 m))

/-- The registers the whole keeps are kept by every step. -/
theorem cs_keep (X : ConsSemPre (Map := Map) lib K L th jq hed hs tel g0 gS g2 g3 g1 nq np nex) {ned : Need}
    (hned : NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned) (x : Nat)
    (hx : KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x) :
    ¬ NMem np.laz.sure.ned x ∧ ¬ NMem nq.laz.sure.ned x ∧ ¬ NMem hed.sure.ned x ∧ ¬ NMem tel.sure.ned x := by
  have hx := keepN_suOf.mp hx
  have h : (NMem np.laz.sure.ned x ∨ NMem nq.laz.sure.ned x ∨ NMem hed.sure.ned x ∨ NMem tel.sure.ned x) →
      False := fun m => by
    rcases hx.1 with h | h
    · exact hx.2 (X.orig x h m)
    · exact cs_ned X hned x h m
  exact ⟨fun m => h (Or.inl m), fun m => h (Or.inr (Or.inl m)), fun m => h (Or.inr (Or.inr (Or.inl m))),
    fun m => h (Or.inr (Or.inr (Or.inr m)))⟩

/-- **The step from the second part's jump `jq` to the split's block `jo`**
(B11): it fills the split's half `hs` with the first part's value from `ned`,
the first part's witness `dp` and the agreement of the whole's entries, using
registers from `g2.re` on that are not `ned`'s or `dp`'s, or crashes where the
value does not fit `hs`.  Without parking it is nothing (`consFill_refl`:
`jo = jq`, `hs = hed.sure`); when `+past` parks the first part's half behind a
block, it is that block, filled by the first part's front. -/
def ConsFill (lib : Lib) (Qp : Wit) (hed : Lazy S) (hs : Sure S) (jq jo : Jmp) (L : Lazy S) (g0 g2 g1 : Gen Map)
    (nex : NextL S) : Prop :=
  ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
    ∀ (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul s0 s : Noun),
      NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned →
      (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 nex.laz s0 s) →
    ∀ (st' : σ) (t : Trace) (R : Map (Option Noun)) (x : Noun) (dp : Need) (wp : Noun), Qp s x dp wp →
      HoldsN ned R s0 → HoldsN dp R wp → FitsS hed.sure x → HoldsN hed.sure.ned R x →
      (FitsS hs x → ∃ R', goJ lib O c gul st' R t jq = goJ lib O c gul st' R' t jo ∧ HoldsN hs.ned R' x ∧
        ∀ z, (z < g2.re ∨ NMem ned z ∨ NMem dp z) → ¬ NMem hs.ned z → SkaModel.read z R' = SkaModel.read z R) ∧
      (¬ FitsS hs x → goJ lib O c gul st' R t jq = some (Tone.two t, st'))

/-- **No step between the second part and the split's block** (no parking). -/
theorem consFill_refl (lib : Lib) (Qp : Wit) (hed : Lazy S) (jq : Jmp) (L : Lazy S) (g0 g2 g1 : Gen Map)
    (nex : NextL S) : ConsFill (Map := Map) lib Qp hed hed.sure jq jq L g0 g2 g1 nex :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ R _ _ _ _ _ _ fx hH => ⟨fun _ => ⟨R, rfl, hH, fun _ _ _ => rfl⟩, fun nf => absurd fx nf⟩

/-- **The step from `jq = jmp0 o` to `jo` is a block `o` that fills `hs`**
(B11): from the entry semantics of `o` (its fill from `ned`, the first part's
witness `dp` and its value, then `hop jo`). -/
theorem consFill_entA (lib : Lib) {Qp : Wit} {hed : Lazy S} {hs : Sure S} {o : Nat} {jo : Jmp} {L : Lazy S}
    {g0 g2 g1 : Gen Map} {nex : NextL S}
    (E : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul s0 s : Noun),
        NedOK g0.re g1.re (SuOf nex.laz) (GoalReg L) ned →
        (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g1 nex.laz s0 s) →
      ∀ (st' : σ) (t : Trace) (x : Noun) (dp : Need) (wp : Noun), Qp s x dp wp →
        EntA lib O c gul st' t (Need.pair (Need.pair ned dp) Need.none) g2.re [hs] o [] (Termin.hop jo)
          (C (C s0 wp) x) x) :
    ConsFill (Map := Map) lib Qp hed hs (jmp0 o) jo L g0 g2 g1 nex := by
  intro cf hcf c ned σ O gul s0 s hned ag st' t R x dp wp hq hn hd _ _
  obtain ⟨A, hf, hj⟩ := E cf hcf c ned σ O gul s0 s hned ag st' t x dp wp hq
  have HN : HoldsN (Need.pair (Need.pair ned dp) Need.none) R (C (C s0 wp) x) := ⟨⟨hn, hd⟩, trivial⟩
  refine ⟨fun fh => ?_, fun nf => ?_⟩
  · obtain ⟨R', ru, hh, k⟩ := (hf R HN).1 (fun L' hL' => by rw [List.mem_singleton.mp hL']; exact fh)
    refine ⟨R', by rw [hj R HN, ru [] (Termin.hop jo), execBlob_hop], (hh hs (List.mem_singleton_self _)).1,
      fun z hz hs' => k z ?_ ?_⟩
    · rcases hz with h | h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
    · intro L' hL'; rw [List.mem_singleton.mp hL']; exact hs'
  · rw [hj R HN]; exact (hf R HN).2 ⟨hs, List.mem_singleton_self _, nf⟩ [] (Termin.hop jo)

/-- **The parked half's block is the step** (B11): when `+past` parked the
first part's half `hs` at `o` (the first part's goal `[bunt ~ [o hs]]`, the
block `o = [hop jo]` emitted before the second part, which jumps to `o`), the
first part's front at `o` (`FrontsG`, not re-pointed) under the code's view
of `o` as the first part's result `np` sees it (`ConsSemPre.viewP`: the
whole's entry at `o` when the first part keeps it, else `o`'s block, at a
label that is not `q`'s) makes `ConsFill` (`entA_front_view`,
`consFill_entA`).  Track B28: or the first part re-pointed `o` (`+fork`'s
`insertHop`), and its `FrontRG` at `o` under that same view is the step. -/
theorem consFill_park {o : Nat} (hjo : jo.args = [])
    (X : ConsSemPre (Map := Map) lib K L th jo (mk Sure.bunt [] [(o, ofSure hs)]) hs tel g0 gS g2 g3 g1 nq np nex)
    (Sp : FrontsG (Map := Map) Qp false g2 g3 (mk Sure.bunt [] [(o, ofSure hs)]) np)
    (hb : HoonMap.get g2.blocks o = some ⟨[], [], Termin.hop jo⟩)
    (l0 : g0.bo ≤ o) (l3 : o < g3.bo) (hq : o ∉ (entries nq.laz).map Prod.fst)
    (hgh : ∀ x, x < g0.re → GoalReg (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S) x → GoalReg L x) :
    ConsFill (Map := Map) lib Qp (mk Sure.bunt [] [(o, ofSure hs)]) hs (jmp0 o) jo L g0 g2 g1 nex := by
  have re1 := X.re3; have re2 := X.re2; have reS := X.reS; have re0 := X.re0
  refine consFill_entA lib (fun cf hcf c ned σ O gul s0 s hned ag st' t x dp wp hq' => ?_)
  have eE : entries (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S) = [(o, ofSure hs)] := by
    simp [entries, bondEntries, forkEntries, entries_ofSure]
  have ho : o ∈ (entries (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S)).map Prod.fst := by simp [eE]
  have hnP : NedOK g2.re g3.re (SuOf np.laz) (GoalReg (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S)) ned :=
    fun z hz => (hned.two hz).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (Or.inr ⟨by omega, fun hg => h.2 (hgh z h.1 hg)⟩))
  have e1 : suresAt (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S) o = [hs] := by
    unfold suresAt; rw [eE]; simp [ofSure, sure_mk]
  rcases Sp o ho with ⟨F, hF, FP⟩ | ⟨hr, FR⟩
  · have E := entA_front_view hF (FP cf (cs_hc hcf re1 X.c3)) hb
      (X.viewP cf hcf c ned σ O gul s0 s hned ag o l0 l3 hq st' t) hnP hq'
    rw [e1, show gsE false (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S) = Need.none from rfl, List.map_nil,
      renJmp_nil _ hjo] at E
    exact E
  · obtain ⟨B, fin, hB, FR⟩ := FR
    rw [hb] at hB
    cases hB
    obtain ⟨-, -, F1, o1, -, -, -, hb3, -⟩ := hr
    have hent : ∀ (st'' : σ) (t'' : Trace), ∃ b, HoonMap.get g3.blocks o = some b ∧
        EntA lib O c gul st'' t'' ned g3.re (suresAt np.laz o) o (unproxyBlob cf b).body (unproxyBlob cf b).fin
          s0 s := fun st'' t'' => by
      have V := X.viewP cf hcf c ned σ O gul s0 s hned ag o l0 l3 hq st'' t''
      by_cases hk : o ∈ (entries np.laz).map Prod.fst
      · obtain ⟨B3, th3, hb3', E3⟩ := V.1 hk
        exact ⟨_, hb3', by simpa only [unproxyBlob, renBlob, renFin] using E3⟩
      · refine ⟨_, hb3, ?_⟩
        rw [suresAt_nil hk]
        exact EntA.ofBlock (A := []) (by rw [V.2 hk, hb3]; rfl) fillSemL_nil_nil
    have E := FR cf (cs_hc hcf re1 X.c3) lib σ O c gul ned s0 s x dp wp hnP hq'
      (X.agP cf hcf c ned σ O gul s0 s hned ag) hent st' t
    simp only [unproxyBlob, renBlob, renFin, List.map_nil] at E
    rw [e1, show gsE false (mk Sure.bunt [] [(o, ofSure hs)] : Lazy S) = Need.none from rfl,
      renJmp_nil _ hjo] at E
    exact E

/-- **`SemG` of the general cons** (B9: at the parts' tones, `cs_goal_cons`;
the second part pure only where the first's half can fail, `Mq`). -/
theorem semG_consG (M : MinkCC lib P K f fp fq) (Mq : MinkEq lib (fun s => P s ∧ ∃ x, ¬ FitsS hed.sure x) fq q)
    (Sp : SemG lib N P fp hed nq.th Qp g2 g3 np) (Sq : SemG lib N P fq tel jq Qq gS g2 nq)
    (dp3 : ∀ s v d w r, Qp s v d w → NMem d r → g2.re ≤ r ∧ r < g3.re)
    (dq2 : ∀ s v d w r, Qq s v d w → NMem d r → gS.re ≤ r ∧ r < g2.re)
    (hgh : ∀ x, x < g0.re → GoalReg hed x → GoalReg L x) (hgt : ∀ x, x < g0.re → GoalReg tel x → GoalReg L x)
    (X : ConsSemPre (Map := Map) lib K L th jo hed hs tel g0 gS g2 g3 g1 nq np nex)
    (F : ConsFill (Map := Map) lib Qp hed hs jq jo L g0 g2 g1 nex) :
    SemG lib N P f L th (consWit K Qp Qq) g0 g1 nex := by
  intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
  obtain ⟨n', hn', rh, eh, H⟩ := M.fwd hs hm
  have hF' := oracleFwd_le hF hn'
  have re1 := X.re3; have re2 := X.re2; have reS := X.reS; have re0 := X.re0
  obtain ⟨regs1, hj, hP1, hQ1, hk1⟩ := X.copy cf hcf c (ag st t).1 σ O gul st t regs s hh
  have hn1 : HoldsN ned regs1 s0 := HoldsN.agree _ (fun z hz => hk1 z
    (fun m => cs_ned X hned z hz (Or.inl m)) (fun m => cs_ned X hned z hz (Or.inr (Or.inl m)))) hn
  have hnP : NedOK g2.re g3.re (SuOf np.laz) (GoalReg hed) ned := fun z hz =>
    (hned.two hz).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (Or.inr ⟨by omega, fun hg => h.2 (hgh z h.1 hg)⟩))
  have hnQ : ∀ dp : Need, (∀ z, NMem dp z → g2.re ≤ z) →
      NedOK gS.re g2.re (SuOf nq.laz) (GoalReg tel) (Need.pair ned dp) := fun dp hdp =>
    NedOK.pair (fun z hz => (hned.two hz).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (Or.inr ⟨by omega, fun hg => h.2 (hgt z h.1 hg)⟩))) (nedOK_of_ge hdp)
  have HP := Sp cf (cs_hc hcf re1 X.c3) c ned σ Inv ν O n' gul hN hS hF' st t tm s0 s rh hI htr hs eh
    (X.agP cf hcf c ned σ O gul s0 s hned ag) hnP regs1 hP1 hn1
  replace HP := GoalSemCMD.mono (fun x hx => KeepN.old hx) (fun _ _ _ h => h) HP
  have Srun := X.split cf hcf c (ag st t).1
  suffices CG : ∃ r', ConsT tm K (fun rt => minkF lib gul n' tm s fq = some rt) rh r' ∧
      GoalSemCMD lib O c gul Inv ν (KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned) st regs t tm
        nex.th L.sure th (consWit K Qp Qq s) r' by
    obtain ⟨r', CT, HG⟩ := CG
    rw [consT_unique (fun a b ha hb => Option.some.inj (ha.symm.trans hb)) H CT]
    exact HG
  refine cs_goal_cons (lo0 := g0.re) (loS := gS.re) (lo2 := g2.re) hj hQ1 hn1
    (fun z hz => hk1 z (cs_keep X hned z hz).1 (cs_keep X hned z hz).2.1) HP ?_ ?_ X.sH X.sfit X.snone
    (fun st' R x y dp wp hq fx hH hT hn' hd hI' hle' => by
      have Fl := F cf hcf c ned σ O gul s0 s hned ag st' t R x dp wp hq hn' hd fx hH
      refine ⟨fun z hk fh => ?_, fun nf => ⟨Tone.two t, st', hI', Needs.le_refl _, Fl.2 nf,
        ToneRel.two (htr.imp fun _ _ => FrameRel.mono hle')⟩⟩
      obtain ⟨R1, e1, hS1, k1⟩ := Fl.1 fh
      have hT1 : HoldsN tel.sure.ned R1 y := HoldsN.agree _ (fun w hw => k1 w
        (Or.inl (by have := X.tlo w hw; omega)) (fun m => (X.hks w m).2 hw)) hT
      obtain ⟨R', e2, hL, k2⟩ := Srun σ O gul st' t R1 x y z hk hS1 hT1
      refine ⟨R', e1.trans e2, hL, fun w h1 h2 h3 => (k2 w h1 h2).trans (k1 w h3 (fun m => ?_))⟩
      rcases (X.hks w m).1 with h | ⟨l1, l2⟩
      · exact h1 h
      · omega)
    X.qk X.hk (fun z hz m => cs_ned X hned z hz (Or.inr (Or.inr (Or.inl m))))
    (fun z hz m => cs_ned X hned z hz (Or.inr (Or.inr (Or.inr m))))
    (fun v d w z hq hz => ⟨fun m => by have := X.tlo z m; have := (dp3 s v d w z hq hz).1; omega,
      fun m => by have := X.llo z m; have := (dp3 s v d w z hq hz).1; omega,
      by have := (dp3 s v d w z hq hz).1; omega⟩)
    (fun v d w z hq hz => ⟨fun m => by have := X.llo z m; have := (dq2 s v d w z hq hz).1; omega,
      (dq2 s v d w z hq hz).1, (dq2 s v d w z hq hz).2⟩) ?_
  · intro x st1 regs2 dp wp hx hI1 hle1 hq1 hQ2 hN2 hj2
    rcases H with ⟨hne, _⟩ | ⟨x', ex', rt, et, _⟩
    · exact absurd hx (hne x)
    · have HQ := Sq cf (cs_hc hcf (by omega) X.c2) c (Need.pair ned dp) σ Inv ν O n' gul hN hS hF' st1 t tm
        (C s0 wp) s rt hI1 (htr.imp fun _ _ => FrameRel.mono hle1) hs et
        (X.agQ cf hcf c ned σ O gul s0 s dp wp hned (fun z hz => dp3 s x dp wp z hq1 hz) ag)
        (hnQ dp (fun z hz => (dp3 s x dp wp z hq1 hz).1)) regs2 hQ2 hN2
      exact ⟨rt, et, GoalSemCMD.mono (fun x hx => KeepN.old hx) (fun _ _ _ h => h) HQ⟩
  · intro x hx fx
    rcases H with ⟨hne, _⟩ | ⟨x', ex', rt, et, _⟩
    · exact absurd hx (hne x)
    · refine ⟨rt, et, ?_⟩
      rw [(Mq s ⟨hs, x, fx⟩ gul tm rt).mp ⟨n', et⟩]
      cases pureEval q s with
      | none => exact Or.inl rfl
      | some y => exact Or.inr ⟨y, rfl⟩
  · intro z hz
    obtain ⟨n1, n2, n3, n4⟩ := cs_keep X hned z hz
    have hz := keepN_suOf.mp hz
    exact ⟨⟨hz.1.imp (fun h => by omega) id, n3⟩, hz.1.imp (fun h => by omega) id, n4, hz.2,
      hz.1.elim Or.inl (fun h => (hned.two h).elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl h'.1))⟩

/-- **`SemGW` of the general cons** (B9: at the parts' tones, `cs_goal_cons`,
`MinkCC.bwdT`). -/
theorem semGW_consG (M : MinkCC lib P K f fp fq) (Mq : MinkEq lib (fun s => P s ∧ ∃ x, ¬ FitsS hed.sure x) fq q)
    (Sp : SemGW lib N P fp hed nq.th Qp g2 g3 np) (Sq : SemGW lib N P fq tel jq Qq gS g2 nq)
    (dp3 : ∀ s v d w r, Qp s v d w → NMem d r → g2.re ≤ r ∧ r < g3.re)
    (dq2 : ∀ s v d w r, Qq s v d w → NMem d r → gS.re ≤ r ∧ r < g2.re)
    (hgh : ∀ x, x < g0.re → GoalReg hed x → GoalReg L x) (hgt : ∀ x, x < g0.re → GoalReg tel x → GoalReg L x)
    (X : ConsSemPre (Map := Map) lib K L th jo hed hs tel g0 gS g2 g3 g1 nq np nex)
    (F : ConsFill (Map := Map) lib Qp hed hs jq jo L g0 g2 g1 nex) :
    SemGW lib N P f L th (consWit K Qp Qq) g0 g1 nex := by
  intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
  have re1 := X.re3; have re2 := X.re2; have reS := X.reS; have re0 := X.re0
  obtain ⟨regs1, hj, hP1, hQ1, hk1⟩ := X.copy cf hcf c (ag st t).1 σ O gul st t regs s hh
  have hn1 : HoldsN ned regs1 s0 := HoldsN.agree _ (fun z hz => hk1 z
    (fun m => cs_ned X hned z hz (Or.inl m)) (fun m => cs_ned X hned z hz (Or.inr (Or.inl m)))) hn
  have hnP : NedOK g2.re g3.re (SuOf np.laz) (GoalReg hed) ned := fun z hz =>
    (hned.two hz).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (Or.inr ⟨by omega, fun hg => h.2 (hgh z h.1 hg)⟩))
  have hnQ : ∀ dp : Need, (∀ z, NMem dp z → g2.re ≤ z) →
      NedOK gS.re g2.re (SuOf nq.laz) (GoalReg tel) (Need.pair ned dp) := fun dp hdp =>
    NedOK.pair (fun z hz => (hned.two hz).elim (fun h => Or.inl (by omega))
      (fun h => Or.inr (Or.inr ⟨by omega, fun hg => h.2 (hgt z h.1 hg)⟩))) (nedOK_of_ge hdp)
  obtain ⟨rh, mh, HP⟩ := Sp cf (cs_hc hcf re1 X.c3) c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
    (X.agP cf hcf c ned σ O gul s0 s hned ag) hnP regs1 hP1 hn1 res
    (by rw [← hj]; exact hres)
  replace HP := GoalSemCMD.mono (fun x hx => KeepN.old hx) (fun _ _ _ h => h) HP
  have Srun := X.split cf hcf c (ag st t).1
  suffices CG : ∃ r', ConsT tm K (Mink lib gul tm s fq) rh r' ∧
      GoalSemCMD lib O c gul Inv ν (KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned) st regs t tm
        nex.th L.sure th (consWit K Qp Qq s) r' by
    obtain ⟨r', CT, HG⟩ := CG
    exact ⟨r', M.bwdT hs mh CT, HG⟩
  refine cs_goal_cons (lo0 := g0.re) (loS := gS.re) (lo2 := g2.re) hj hQ1 hn1
    (fun z hz => hk1 z (cs_keep X hned z hz).1 (cs_keep X hned z hz).2.1) HP ?_ ?_ X.sH X.sfit X.snone
    (fun st' R x y dp wp hq fx hH hT hn' hd hI' hle' => by
      have Fl := F cf hcf c ned σ O gul s0 s hned ag st' t R x dp wp hq hn' hd fx hH
      refine ⟨fun z hk fh => ?_, fun nf => ⟨Tone.two t, st', hI', Needs.le_refl _, Fl.2 nf,
        ToneRel.two (htr.imp fun _ _ => FrameRel.mono hle')⟩⟩
      obtain ⟨R1, e1, hS1, k1⟩ := Fl.1 fh
      have hT1 : HoldsN tel.sure.ned R1 y := HoldsN.agree _ (fun w hw => k1 w
        (Or.inl (by have := X.tlo w hw; omega)) (fun m => (X.hks w m).2 hw)) hT
      obtain ⟨R', e2, hL, k2⟩ := Srun σ O gul st' t R1 x y z hk hS1 hT1
      refine ⟨R', e1.trans e2, hL, fun w h1 h2 h3 => (k2 w h1 h2).trans (k1 w h3 (fun m => ?_))⟩
      rcases (X.hks w m).1 with h | ⟨l1, l2⟩
      · exact h1 h
      · omega)
    X.qk X.hk (fun z hz m => cs_ned X hned z hz (Or.inr (Or.inr (Or.inl m))))
    (fun z hz m => cs_ned X hned z hz (Or.inr (Or.inr (Or.inr m))))
    (fun v d w z hq hz => ⟨fun m => by have := X.tlo z m; have := (dp3 s v d w z hq hz).1; omega,
      fun m => by have := X.llo z m; have := (dp3 s v d w z hq hz).1; omega,
      by have := (dp3 s v d w z hq hz).1; omega⟩)
    (fun v d w z hq hz => ⟨fun m => by have := X.llo z m; have := (dq2 s v d w z hq hz).1; omega,
      (dq2 s v d w z hq hz).1, (dq2 s v d w z hq hz).2⟩) ?_
  · intro x st1 regs2 dp wp hx hI1 hle1 hq1 hQ2 hN2 hj2
    obtain ⟨rt, mt, HQ⟩ := Sq cf (cs_hc hcf (by omega) X.c2) c (Need.pair ned dp) σ Inv ν O gul hN hS hB st1 t tm
      (C s0 wp) s hI1 (htr.imp fun _ _ => FrameRel.mono hle1) hs
      (X.agQ cf hcf c ned σ O gul s0 s dp wp hned (fun z hz => dp3 s x dp wp z hq1 hz) ag)
      (hnQ dp (fun z hz => (dp3 s x dp wp z hq1 hz).1)) regs2 hQ2 hN2 res (by rw [← hj2, ← hj]; exact hres)
    exact ⟨rt, mt, GoalSemCMD.mono (fun x hx => KeepN.old hx) (fun _ _ _ h => h) HQ⟩
  · intro x hx fx
    refine ⟨_, (Mq s ⟨hs, x, fx⟩ gul tm _).mpr rfl, ?_⟩
    cases pureEval q s with
    | none => exact Or.inl rfl
    | some y => exact Or.inr ⟨y, rfl⟩
  · intro z hz
    obtain ⟨n1, n2, n3, n4⟩ := cs_keep X hned z hz
    have hz := keepN_suOf.mp hz
    exact ⟨⟨hz.1.imp (fun h => by omega) id, n3⟩, hz.1.imp (fun h => by omega) id, n4, hz.2,
      hz.1.elim Or.inl (fun h => (hned.two h).elim (fun h' => Or.inr (by omega)) (fun h' => Or.inl h'.1))⟩

/-- **The sure part of the general cons**: `SemG`, `SemGW` and `nec` from the
parts' `RunOKGen` and `ConsSemPre`.  B9: a part may call; each part's
`+mink` is its pure value only where the other part's need can fail (`Mp`:
where `q`'s result does not fit; `Mq`: where `p`'s half can fail), so a
calling `p` runs over a parked `q` (its result asks nothing). -/
theorem semCoreG_consG (M : MinkCC lib P K f fp fq)
    (Mp : MinkEq lib (fun s => P s ∧ ¬ FitsS nq.laz.sure s) fp p)
    (Mq : MinkEq lib (fun s => P s ∧ ∃ x, ¬ FitsS hed.sure x) fq q)
    {xq xp : Bool} (Rq : RunOKGen (Map := Map) lib N P fq tel jq Qq xq gS g2 nq)
    (Rp : RunOKGen (Map := Map) lib N P fp hed nq.th Qp xp g2 g3 np)
    (hgh : ∀ x, x < g0.re → GoalReg hed x → GoalReg L x) (hgt : ∀ x, x < g0.re → GoalReg tel x → GoalReg L x)
    (X : ConsSemPre (Map := Map) lib K L th jo hed hs tel g0 gS g2 g3 g1 nq np nex)
    (F : ConsFill (Map := Map) lib Qp hed hs jq jo L g0 g2 g1 nex) :
    SemG lib N P f L th (consWit K Qp Qq) g0 g1 nex ∧
    SemGW lib N P f L th (consWit K Qp Qq) g0 g1 nex ∧
    ∀ s, P s → ¬ FitsS nex.laz.sure s → NecC lib f (CGoal.next L.sure th) s :=
  ⟨semG_consG M Mq Rp.sem Rq.sem Rp.dreg Rq.dreg hgh hgt X F,
   semGW_consG M Mq Rp.semB Rq.semB Rp.dreg Rq.dreg hgh hgt X F,
   nec_consG M Mp Mq Rp.nec Rq.nec X.cfit X.sH X.sfit⟩

/-- **`MinkEq` on fewer subjects.** -/
theorem MinkEq.sub {lib : Lib} {P P' : Noun → Prop} {f : Noun} {nm : Nomm} (h : MinkEq lib P f nm)
    (hP : ∀ s, P' s → P s) : MinkEq lib P' f nm := fun s hs => h s (hP s hs)

end Asm

#check @cs_goal_cons
#check @nec_consG
#check @ConsSemPre
#check @ConsFill
#check @consFill_refl
#check @consFill_entA
#check @consFill_park
#check @semG_consG
#check @semGW_consG
#check @semCoreG_consG

end Comp
end SkaModel
end Formalization
