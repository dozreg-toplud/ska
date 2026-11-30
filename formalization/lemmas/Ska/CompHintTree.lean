import lemmas.Ska.CompHintLS

/-!
# The class with hints `CallTreeH` and its contract at the top (README Gaps 24.12)

* The bridges for a part without hints (`runLCH_eq`): `LOKSFM.toH`,
  `JNewLSM.toH`, `JNewLSFM.toH` (and `LOKSM.toH`, `CompHintLOKS.lean`).
* A static hint whose tag is not kept (`hintStatic tag = false`) is its
  formula for every relation (`runLCH_n11s`, `minkAs_n11s`):
  `LOKSH.n11s`, `LOKSFH.n11s`, `JNewLSH.n11s`, `JNewLSFH.n11s`.
* `CallTreeH`: `CallTreeD` (no hint) as a leaf, the cons, the indirect call,
  `[7 p q]`, `[4 p]`, `[3 p]`, `[5 p q]` with parts in `CallTreeH`, and
  `[11 tag f]` with a tag not kept around a member that is not pure (so the
  hint is `+hinted`, as `+past` reads it: a non-kept tag around a pure
  formula is neither pure nor hinted, the first blocker of the rest).
* `lokSH_callTreeH`, `callTreeH_done`, **`finishLUCH_contractCallTreeH`**
  (both halves, traces included), `finishLUCH_bellContractCallTreeH`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]
variable {snd : Nomm → NeedOrd → Bool}

/-! ## Parts without hints -/

theorem LOKSFM.toH {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSFM (S := S) (Map := Map) lib N env P f nm) (hh : nm.noHint = true) :
    LOKSFH (S := S) (Map := Map) snd lib N env P f nm :=
  ⟨fun hc hr => H.clean hc (by rwa [runLCH_eq env snd true nm hh] at hr),
   fun hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H.run hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
      (by rwa [runLCH_eq env snd true nm hh] at hr)⟩

theorem JNewLSM.toH {env : CallEnv} {nm : Nomm} (H : JNewLSM (S := S) (Map := Map) env nm) (hh : nm.noHint = true) :
    JNewLSH (S := S) (Map := Map) snd env nm :=
  fun hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce (by rwa [runLCH_eq env snd true nm hh] at hr)

theorem JNewLSFM.toH {env : CallEnv} {nm : Nomm} (H : JNewLSFM (S := S) (Map := Map) env nm)
    (hh : nm.noHint = true) : JNewLSFH (S := S) (Map := Map) snd env nm :=
  fun hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
      (by rwa [runLCH_eq env snd true nm hh] at hr)

/-! ## A static hint not kept -/

section N11s
variable {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {q : Nomm} {tag : Nat}

theorem LOKSH.n11s {x : Bool} (hs : hintStatic tag = false) (body : Noun)
    (H : LOKSH (S := S) (Map := Map) snd x lib N env P f q) :
    LOKSH (S := S) (Map := Map) snd x lib N env P (n3 (A 11) (A tag) f) (Nomm.n11s tag q body) :=
  ⟨fun hc hr => H.clean hc (by rwa [runLCH_n11s env snd true hs] at hr),
   fun hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (fun ⟨⟨Q, R⟩, a, b, c, d⟩ => ⟨⟨Q, R.minkAs (minkAs_n11s lib tag f)⟩, a, b, c, d⟩)
      (H.run hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
        (by rwa [runLCH_n11s env snd true hs] at hr))⟩

theorem LOKSFH.n11s (hs : hintStatic tag = false) (body : Noun)
    (H : LOKSFH (S := S) (Map := Map) snd lib N env P f q) :
    LOKSFH (S := S) (Map := Map) snd lib N env P (n3 (A 11) (A tag) f) (Nomm.n11s tag q body) :=
  ⟨fun hc hr => H.clean hc (by rwa [runLCH_n11s env snd true hs] at hr),
   fun hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (fun ⟨⟨Q, R⟩, a, b, c, d⟩ => ⟨⟨Q, R.minkAs (minkAs_n11s lib tag f)⟩, a, b, c, d⟩)
      (H.run hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
        (by rwa [runLCH_n11s env snd true hs] at hr))⟩

theorem JNewLSH.n11s (hs : hintStatic tag = false) (body : Noun) (H : JNewLSH (S := S) (Map := Map) snd env q) :
    JNewLSH (S := S) (Map := Map) snd env (Nomm.n11s tag q body) :=
  fun hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce (by rwa [runLCH_n11s env snd true hs] at hr)

theorem JNewLSFH.n11s (hs : hintStatic tag = false) (body : Noun) (H : JNewLSFH (S := S) (Map := Map) snd env q) :
    JNewLSFH (S := S) (Map := Map) snd env (Nomm.n11s tag q body) :=
  fun hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
      (by rwa [runLCH_n11s env snd true hs] at hr)

end N11s

/-! ## A dynamic hint not kept, with a safe clue -/

/-- **`+mink` runs `f'` as `f` on the subjects of `P`.** -/
structure MinkAsP (lib : Lib) (P : Noun → Prop) (f' f : Noun) : Prop where
  fwd : ∀ {gul : Noun} {n : Nat} {tm : Trace} {s : Noun} {r : Tone}, P s → minkF lib gul n tm s f' = some r →
    ∃ n', n' ≤ n ∧ minkF lib gul n' tm s f = some r
  bwd : ∀ {gul : Noun} {tm : Trace} {s : Noun} {r : Tone}, P s → Mink lib gul tm s f r → Mink lib gul tm s f' r

/-- **A clue that never crashes** on the subjects of `P` and always
returns (what `+safe-nomm` says of a clue's nomm, for its formula). -/
structure ClueSafe (lib : Lib) (P : Noun → Prop) (fh : Noun) : Prop where
  ret : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fh = some rc →
    ∃ k, rc = Tone.zero k
  mink : ∀ {s gul : Noun} {tm : Trace}, P s → ∃ k, Mink lib gul tm s fh (Tone.zero k)

theorem stopTag_of_dyn {tag : Nat} (h : hintDynamic tag = false) : stopTag tag = false := by
  unfold hintDynamic at h
  unfold stopTag
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  omega

theorem minkF_n11d (lib : Lib) (gul : Noun) (n : Nat) (tm : Trace) (s : Noun) {tag : Nat}
    (hs : hintDynamic tag = false) (fh f : Noun) :
    minkF lib gul (n + 1) tm s (n3 (A 11) (C (A tag) fh) f) =
      tbind (minkF lib gul n tm s fh) fun _ => minkF lib gul n tm s f := by
  show tbind (minkF lib gul n tm s fh) (fun c => tbind (minkF lib gul n
    (if stopTag tag = true then (tag, c) :: tm else tm) s f) fun p => some (Tone.zero p)) = _
  simp only [stopTag_of_dyn hs, Bool.false_eq_true, if_false, tbind_zero]

/-- **A dynamic hint that is not `hint-dynamic`, with a safe clue, runs as
its formula** on the subjects of `P`. -/
theorem minkAsP_n11d (lib : Lib) {P : Noun → Prop} {tag : Nat} (hs : hintDynamic tag = false) {fh : Noun}
    (hc : ClueSafe lib P fh) (f : Noun) : MinkAsP lib P (n3 (A 11) (C (A tag) fh) f) f where
  fwd := fun {gul n tm s r} hP h => by
    cases n with
    | zero => simp [minkF] at h
    | succ n =>
      rw [minkF_n11d lib gul n tm s hs] at h
      rcases e : minkF lib gul n tm s fh with _ | rc
      · rw [e] at h; cases h
      · obtain ⟨k, rfl⟩ := hc.ret hP e
        rw [e] at h
        exact ⟨n, Nat.le_succ n, h⟩
  bwd := fun {gul tm s r} hP ⟨n, h⟩ => by
    obtain ⟨k, m, hm⟩ := hc.mink (gul := gul) (tm := tm) hP
    refine ⟨max n m + 1, ?_⟩
    rw [minkF_n11d lib gul _ tm s hs, minkF_le lib gul (Nat.le_max_right n m) tm s fh _ hm]
    exact minkF_le lib gul (Nat.le_max_left n m) tm s f r h

theorem RunOKLB.minkAsP {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {x : Bool} {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAsP lib P f' f)
    (R : RunOKLB (Map := Map) lib N P f L th Q x g0 g1 nex) : RunOKLB (Map := Map) lib N P f' L th Q x g0 g1 nex where
  re := R.re
  bo := R.bo
  drop := R.drop
  keep := R.keep
  grow := R.grow
  cfr := R.cfr
  lo := R.lo
  hi := R.hi
  ent := R.ent
  regs := R.regs
  dist := R.dist
  eregs := R.eregs
  labs := R.labs
  nodup := R.nodup
  dreg := R.dreg
  nec := fun s hs hfit => by
    obtain ⟨h1, h2⟩ := R.nec s hs hfit
    refine ⟨fun gul n tm r h => ?_, fun gul tm => ?_⟩
    · obtain ⟨n', -, h'⟩ := M.fwd hs h
      exact h1 gul n' tm r h'
    · obtain ⟨r, hm, hb⟩ := h2 gul tm
      exact ⟨r, M.bwd hs hm, hb⟩
  ncond := R.ncond
  econd := R.econd
  front := R.front
  sem := fun cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI ht hP hm => by
    obtain ⟨n', hn, h'⟩ := M.fwd hP hm
    exact R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn) st t tm s0 s r hI ht hP h'
  semB := fun cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg => by
    obtain ⟨r, hm, hg'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg
    exact ⟨r, M.bwd hP hm, hg'⟩

theorem RunOKLS.minkAsP {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {x : Bool} {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAsP lib P f' f)
    (R : RunOKLS (Map := Map) lib N P f L th Q x g0 g1 nex) : RunOKLS (Map := Map) lib N P f' L th Q x g0 g1 nex :=
  { R.toRunOKLB.minkAsP M with fs := R.fs }

theorem RunOKGB.minkAsP {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {goal : CGoal S}
    {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAsP lib P f' f) (R : RunOKGB lib N P f goal g0 g1 nex) :
    RunOKGB lib N P f' goal g0 g1 nex where
  ext := R.ext
  grow := R.grow
  cfr := R.cfr
  lo := R.lo
  hi := R.hi
  ent := R.ent
  regs := R.regs
  dist := R.dist
  eregs := R.eregs
  labs := R.labs
  nodup := R.nodup
  nec := fun s hs hfit => by
    obtain ⟨h1, h2⟩ := R.nec s hs hfit
    refine ⟨fun gul n tm r h => ?_, fun gul tm => ?_⟩
    · obtain ⟨n', -, h'⟩ := M.fwd hs h
      exact h1 gul n' tm r h'
    · obtain ⟨r, hm, hb⟩ := h2 gul tm
      exact ⟨r, M.bwd hs hm, hb⟩
  ncond := R.ncond
  econd := R.econd
  sem := fun cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI ht hP hm => by
    obtain ⟨n', hn, h'⟩ := M.fwd hP hm
    exact R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn) st t tm s0 s r hI ht hP h'
  semB := fun cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg => by
    obtain ⟨r, hm, hg'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg
    exact ⟨r, M.bwd hP hm, hg'⟩

theorem DoneOK.minkAsP {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {g0 g1 : Gen Map} {nex : NextL S}
    (M : MinkAsP lib P f' f) (D : DoneOK lib N P f g0 g1 nex) : DoneOK lib N P f' g0 g1 nex :=
  ⟨D.run.minkAsP M, D.nent, D.flat, D.clean, D.eclean⟩

/-- **A dynamic hint that is not `hint-dynamic`, with a safe clue,
compiles as its formula** (line 4290: `+safe-nomm` of the clue). -/
theorem runLCH_n11d_safe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool)
    {tag : Nat} (hs : hintDynamic tag = false) {h : Nomm} (hh : safeNomm h = true) (sup : Option Nomm) (q : Nomm)
    (body : Noun) (goal : CGoalL S) (region : List Nat) :
    (runLCH env snd mono sup (Nomm.n11d tag h q body) goal region : CM Map (NextL S)) =
      runLCH env snd mono sup q goal region := by
  simp only [runLCH, hs, hh, Bool.not_false, if_true]
  exact bind_pure _

section N11d
variable {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fh : Noun} {q h : Nomm} {tag : Nat}

theorem LOKSH.n11d {x : Bool} (hs : hintDynamic tag = false) (hh : safeNomm h = true) (hc : ClueSafe lib P fh)
    (body : Noun) (H : LOKSH (S := S) (Map := Map) snd x lib N env P f q) (h6 : sixCount h = 0) :
    LOKSH (S := S) (Map := Map) snd x lib N env P (n3 (A 11) (C (A tag) fh) f) (Nomm.n11d tag h q body) :=
  ⟨fun hc' hr => H.clean hc' (by rwa [runLCH_n11d_safe env snd true hs hh] at hr),
   fun hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (fun ⟨⟨Q, R⟩, a, b, c, d⟩ => ⟨⟨Q, R.minkAsP (minkAsP_n11d lib hs hc f)⟩, a, b, c, d⟩)
      (H.run (by simp only [sixCount, h6] at hcount; omega) b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed
        hfl hcs hce (by rwa [runLCH_n11d_safe env snd true hs hh] at hr))⟩

theorem LOKSFH.n11d (hs : hintDynamic tag = false) (hh : safeNomm h = true) (hc : ClueSafe lib P fh)
    (body : Noun) (H : LOKSFH (S := S) (Map := Map) snd lib N env P f q) (h6 : sixCount h = 0) :
    LOKSFH (S := S) (Map := Map) snd lib N env P (n3 (A 11) (C (A tag) fh) f) (Nomm.n11d tag h q body) :=
  ⟨fun hc' hr => H.clean hc' (by rwa [runLCH_n11d_safe env snd true hs hh] at hr),
   fun hF hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (fun ⟨⟨Q, R⟩, a, b, c, d⟩ => ⟨⟨Q, R.minkAsP (minkAsP_n11d lib hs hc f)⟩, a, b, c, d⟩)
      (H.run hF (by simp only [sixCount, h6] at hcount; omega) b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed
        hfl hcs hce (by rwa [runLCH_n11d_safe env snd true hs hh] at hr))⟩

theorem JNewLSH.n11d (hs : hintDynamic tag = false) (hh : safeNomm h = true) (body : Noun)
    (H : JNewLSH (S := S) (Map := Map) snd env q) (h6 : sixCount h = 0) :
    JNewLSH (S := S) (Map := Map) snd env (Nomm.n11d tag h q body) :=
  fun hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H (by simp only [sixCount, h6] at hcount; omega) b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
      (by rwa [runLCH_n11d_safe env snd true hs hh] at hr)

theorem JNewLSFH.n11d (hs : hintDynamic tag = false) (hh : safeNomm h = true) (body : Noun)
    (H : JNewLSFH (S := S) (Map := Map) snd env q) (h6 : sixCount h = 0) :
    JNewLSFH (S := S) (Map := Map) snd env (Nomm.n11d tag h q body) :=
  fun hF hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H hF (by simp only [sixCount, h6] at hcount; omega) b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs
      hce (by rwa [runLCH_n11d_safe env snd true hs hh] at hr)

end N11d

/-! ## The class -/

/-- **`CallTreeD` with hints**: a member of `CallTreeD` without hints, the
constructors of `CallTreeD` but the leaves and the direct call over parts of
the class, and `[11 tag f]` with a tag not kept (`hintStatic tag = false`)
around a member that is not pure (index and subjects of the member). -/
inductive CallTreeH (lib : Lib) (env : CallEnv) (N : Needs) : (Noun → Prop) → Bool → Noun → Nomm → Prop
  | base {P : Noun → Prop} {x : Bool} {f : Noun} {nm : Nomm} :
      CallTreeD lib env N P x f nm → nm.noHint = true → CallTreeH lib env N P x f nm
  | cons {P : Noun → Prop} {b1 b2 : Bool} {a1 a2 b : Noun} {p q : Nomm} :
      CallTreeH lib env N P b1 (C a1 a2) p → CallTreeH lib env N P b2 b q →
      CallTreeH lib env N P (b2 && (b1 || !q.pure)) (C (C a1 a2) b) (Nomm.cons p q)
  | ind {P : Noun → Prop} {b1 b2 : Bool} {b c : Noun} {p q : Nomm} :
      CallTreeH lib env N P b1 b p → CallTreeH lib env N P b2 c q →
      CallTreeH lib env N P true (n3 (A 2) b c) (Nomm.n2 p q Option.none)
  | seven {P : Noun → Prop} {b2 : Bool} {b c : Noun} {p q : Nomm} :
      CallTreeH lib env N P true b p → CallTreeH lib env N (Img lib P b) b2 c q →
      CallTreeH lib env N P b2 (n3 (A 7) b c) (Nomm.n7 p q)
  | four {P : Noun → Prop} {b1 : Bool} {b : Noun} {p : Nomm} :
      CallTreeH lib env N P b1 b p → CallTreeH lib env N P false (n2 (A 4) b) (Nomm.n4 p)
  | three {P : Noun → Prop} {b1 : Bool} {b : Noun} {p : Nomm} :
      CallTreeH lib env N P b1 b p → CallTreeH lib env N P false (n2 (A 3) b) (Nomm.n3 p)
  | five {P : Noun → Prop} {b1 b2 : Bool} {b c : Noun} {p q : Nomm} :
      CallTreeH lib env N P b1 b p → CallTreeH lib env N P b2 c q →
      CallTreeH lib env N P false (n3 (A 5) b c) (Nomm.n5 p q)
  | n11s {P : Noun → Prop} {x : Bool} {f : Noun} {q : Nomm} {tag : Nat} (body : Noun) :
      CallTreeH lib env N P x f q → hintStatic tag = false → q.pure = false →
      CallTreeH lib env N P x (n3 (A 11) (A tag) f) (Nomm.n11s tag q body)
  | n11d {P : Noun → Prop} {x : Bool} {f fh : Noun} {q h : Nomm} {tag : Nat} (body : Noun) :
      CallTreeH lib env N P x f q → hintDynamic tag = false → safeNomm h = true → ClueSafe lib P fh →
      hinted env.cod h = some false → sixCount h = 0 → q.pure = false →
      CallTreeH lib env N P x (n3 (A 11) (C (A tag) fh) f) (Nomm.n11d tag h q body)

section
variable {lib : Lib} {env : CallEnv} {N : Needs}

theorem CallTreeH.sixCount {P : Noun → Prop} {x : Bool} {f : Noun} {nm : Nomm} (h : CallTreeH lib env N P x f nm) :
    sixCount nm = 0 := by
  induction h with
  | base hD _ => exact hD.sixCount
  | cons _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | ind _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | seven _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | four _ ihp => simp only [Comp.sixCount, ihp]
  | three _ ihp => simp only [Comp.sixCount, ihp]
  | five _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | n11s _ _ _ _ ih => simp only [Comp.sixCount, ih]
  | n11d _ _ _ _ _ _ h6 _ ih => simp only [Comp.sixCount, ih, h6]

/-- A static hint not kept is hinted as its formula. -/
theorem hinted_n11s {cod : Bell → Option Bool} {tag : Nat} (hs : hintStatic tag = false) (q : Nomm) (body : Noun) :
    hinted cod (Nomm.n11s tag q body) = hinted cod q := by
  show orB (some (hintStatic tag)) (hinted cod q) = _
  rw [hs]; rfl

end

end Comp
end SkaModel
end Formalization
