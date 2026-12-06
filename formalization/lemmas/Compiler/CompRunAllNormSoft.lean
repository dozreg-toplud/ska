import lemmas.Compiler.CompRunAllNorm
import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.CollapseArms
import lemmas.Ska.CompDirect
import lemmas.Compiler.CompRunSoftTail
import lemmas.Compiler.CompShapeColTot
import lemmas.Compiler.CompSccOne

/-!
# `NormRun` of the soft run `runLCS2`, at every nomm (track W4)

`ClnFor run n` (`CompRunAllNorm.lean`, the run a parameter since track W4) at
`run := runLCS2 env snd`: every run of the fixed soft `+run` from a goal whose
lazy need has only `Clean` sure needs returns a lazy need with only `Clean` sure
needs, at EVERY nomm (no class premise), every `env`, `snd` and state.  One
induction over the nomm (`cln_allS2`), with the arms of `CompRunAllNormArms.lean`
on the `Gen` part (`lstep`: a lifted step is the `CM` step) and the soft steps:

* `clnS_lazyShut` (`+lazy-shut` with `+soft-less`), `clnS_softBond` (`+soft-bond`:
  the sure need of the argument moves into a bond), `lc_pastIf` (`+past-if`),
  `lc_lazyBound` (`+lazy-bound`);
* `%2` (`callLS`: the argument's need is `+need-ord-alloc-regs` of the callee's,
  clean: `needOrdAllocRegs_clean`), `%6` under `%next` (`+kerf` by `kerfS`, `+fork`,
  `+sect`, `lazyShutS`), the hints `%11` (static, dynamic, dropped), `%mean`
  (`+soft-new`, `+soft-bond`) and `%12`.

**`normRun_s2`**: `NormRun (runLCS2 env snd) s0 nm` for every `nm` and `s0`; so
`l2i_allN_s2`: `I1.AllN (l2i nex.laz)` of the `%done` run, the normality
`Compiler.shapeColT_some` asks.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A lifted step of the soft run is the `CM` step on the `Gen`. -/
theorem lstep {α : Type} {m : CM (TreapMap mugF) α} {s s' : GenSf (TreapMap mugF)} {a : α}
    (h : liftS m s = some (a, s')) : m s.g = some (a, s'.g) := by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  exact e

/-! ## The soft steps -/

theorem clnS_lazyShut {o : Nat} {lz l : Lazy CSet} {s s' : GenSf (TreapMap mugF)} (hc : LAll CleanS lz)
    (h : lazyShutS o lz s = some (l, s')) : LAll CleanS l := by
  simp only [lazyShutS, withSoft] at h
  split at h
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hc
  · obtain ⟨r, s1, _, h⟩ := st_bind h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact lc_reg r 0

theorem clnS_softBond {nex nex' : NextL CSet} {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    (hc : LAll CleanS nex.laz) (h : softBond nex region s = some (nex', s')) : LAll CleanS nex'.laz := by
  obtain ⟨⟨sr, fk, bd⟩, th⟩ := nex
  simp only [softBond] at h
  obtain ⟨_, s1, _, h⟩ := st_bind h
  obtain ⟨_, s2, _, h⟩ := st_bind h
  obtain ⟨_, s3, _, h⟩ := st_bind h
  obtain ⟨_, s4, _, h⟩ := st_bind h
  obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨trivial, trivial, ⟨hc.1, trivial, trivial⟩, trivial⟩

theorem lc_pastIf {snd : Nomm → NeedOrd → Bool} {nex nex' : NextL CSet} {nom : Nomm} {region : List Nat}
    {g g' : Gen (TreapMap mugF)} (hn : LAll CleanS nex.laz)
    (h : pastIfL snd nex nom region g = some (nex', g')) : LAll CleanS nex'.laz := by
  obtain ⟨⟨sr, fk, bd⟩, th⟩ := nex
  unfold pastIfL at h
  split at h
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hn
  · obtain ⟨o, g1, _, h⟩ := bind_some h
    obtain ⟨_, g2, _, h⟩ := bind_some h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, hn.2.1, ⟨hn.1, trivial, trivial⟩, hn.2.2⟩

theorem lc_lazyBound {nex nex' : NextL CSet} {region : List Nat} {g g' : Gen (TreapMap mugF)}
    (hn : LAll CleanS nex.laz) (h : lazyBound nex region g = some (nex', g')) : LAll CleanS nex'.laz := by
  simp only [lazyBound] at h
  obtain ⟨o, g1, _, h⟩ := bind_some h
  obtain ⟨_, g2, _, h⟩ := bind_some h
  split at h
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, trivial, walkP_of_lall o hn, trivial⟩
  · cases h

/-- The argument of a call or a deferred `%mean`: `+soft-bond` of a clean need, or the need. -/
theorem clnS_arg {nex0 nex : NextL CSet} {c : Bool} {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    (hc : LAll CleanS nex0.laz)
    (h : (if c then softBond nex0 region else (pure nex0 : CMS (TreapMap mugF) (NextL CSet))) s = some (nex, s')) :
    LAll CleanS nex.laz := by
  split at h
  · exact clnS_softBond hc h
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hc

/-! ## The cases -/

section cases
variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool}

theorem clnS_n0 (ax : Nat) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n0 ax) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  exact cln_n0 env ax msup goal region g.g g'.g nex (lstep h) hg

theorem clnS_n1 (k : Noun) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n1 k) := by
  intro msup goal region g g' nex h hg
  cases goal with
  | next laz th =>
    simp only [runLCS2] at h
    obtain ⟨o, g1, e1, h⟩ := st_bind h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact lc_bunt 0
  | done => simp only [runLCS2] at h; exact cln_n1 env k _ _ _ _ _ _ (lstep h) hg
  | pick z o => simp only [runLCS2] at h; exact cln_n1 env k _ _ _ _ _ _ (lstep h) hg

theorem clnS_n3 {p : Nomm} (ih : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n3 p) := by
  intro msup goal region g g' nex h hg
  cases goal with
  | next laz th =>
    simp only [runLCS2] at h
    split at h
    · exact ih _ _ _ _ _ _ h hg
    · obtain ⟨a, g1, e1, h⟩ := st_bind h
      rcases a with _ | ⟨r, o⟩
      · cases h
      · obtain ⟨⟨z, o'⟩, g2, e2, h⟩ := st_bind h
        obtain ⟨r', g3, e3, h⟩ := st_bind h
        obtain ⟨oc, g4, e4, h⟩ := st_bind h
        exact ih _ _ _ _ _ _ h (lc_reg _ 0)
  | pick z o =>
    simp only [runLCS2] at h
    obtain ⟨r, g1, e1, h⟩ := st_bind h
    obtain ⟨oc, g2, e2, h⟩ := st_bind h
    exact ih _ _ _ _ _ _ h (lc_reg _ 0)
  | done =>
    simp only [runLCS2] at h
    obtain ⟨⟨o0, o1⟩, g1, e1, h⟩ := st_bind h
    obtain ⟨r, g2, e2, h⟩ := st_bind h
    obtain ⟨oc, g3, e3, h⟩ := st_bind h
    exact ih _ _ _ _ _ _ h (lc_reg _ 0)

theorem clnS_n4 {p : Nomm} (ih : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n4 p) := by
  intro msup goal region g g' nex h hg
  cases goal with
  | done =>
    simp only [runLCS2] at h
    obtain ⟨pro, g1, e1, h⟩ := st_bind h
    obtain ⟨arg, g2, e2, h⟩ := st_bind h
    obtain ⟨o, g3, e3, h⟩ := st_bind h
    exact ih _ _ _ _ _ _ h (lc_reg _ 0)
  | pick z o =>
    simp only [runLCS2] at h
    obtain ⟨pro, g1, e1, h⟩ := st_bind h
    obtain ⟨arg, g2, e2, h⟩ := st_bind h
    obtain ⟨o', g3, e3, h⟩ := st_bind h
    exact ih _ _ _ _ _ _ h (lc_reg _ 0)
  | next laz th =>
    simp only [runLCS2] at h
    obtain ⟨a, g1, e1, h⟩ := st_bind h
    obtain ⟨⟨pro, th'⟩, g2, e2, h⟩ := st_bind h
    obtain ⟨arg, g3, e3, h⟩ := st_bind h
    obtain ⟨o, g4, e4, h⟩ := st_bind h
    exact ih _ _ _ _ _ _ h (lc_reg _ 0)

theorem clnS_n5 {p q : Nomm} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n5 p q) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  obtain ⟨rp, g1, e1, h⟩ := st_bind h
  obtain ⟨rq, g2, e2, h⟩ := st_bind h
  obtain ⟨o, g3, e3, h⟩ := st_bind h
  obtain ⟨n2, g4, e4, h⟩ := st_bind h
  obtain ⟨n2', g5, e5, h⟩ := st_bind h
  obtain ⟨n1, g6, e6, e7⟩ := st_bind h
  exact lc_copyL (ihp _ _ _ _ _ _ e6 (lc_reg _ 0)) (lc_past (ihq _ _ _ _ _ _ e4 (lc_reg _ 0)) (lstep e5))
    (lstep e7)

theorem clnS_n7 {p q : Nomm} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n7 p q) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  obtain ⟨nex1, g1, e1, h⟩ := st_bind h
  exact ihp _ _ _ _ _ _ h (ihq _ _ _ _ _ _ e1 hg)

theorem clnS_n10 {a : Nat} {v q : Nomm} (ihv : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) v) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n10 a v q) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  obtain ⟨nx, g1, e1, h⟩ := st_bind h
  have S := lc_simpleNext (gcl_next hg) (lstep e1)
  obtain ⟨⟨don, rec, o⟩, g2, e2, h⟩ := st_bind h
  obtain ⟨cd, cr⟩ := lc_intoL S (lstep e2)
  obtain ⟨nexR, g3, e3, h⟩ := st_bind h
  have cR := lc_past (nex := ⟨rec, jmp0 o⟩) cr (lstep e3)
  obtain ⟨n2, g4, e4, h⟩ := st_bind h
  obtain ⟨n2', g5, e5, h⟩ := st_bind h
  obtain ⟨n1, g6, e6, e7⟩ := st_bind h
  exact lc_copyL (ihq _ _ _ _ _ _ e6 cR) (lc_past (ihv _ _ _ _ _ _ e4 cd) (lstep e5)) (lstep e7)

theorem clnS_cons {p q : Nomm} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.cons p q) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  obtain ⟨goal', g1, e1, h⟩ := st_bind h
  have G : GCl goal' := by
    cases goal with
    | done =>
      obtain ⟨r, g5, h5, e1⟩ := st_bind e1
      obtain ⟨o, g6, h6, e1⟩ := st_bind e1
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      exact lc_reg _ 0
    | pick z o =>
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1; trivial
    | next laz th =>
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1; exact hg
  cases goal' with
  | pick z o =>
    obtain ⟨o', g2, e2, h⟩ := st_bind h
    obtain ⟨n2, g3, e3, h⟩ := st_bind h
    obtain ⟨n2', g4, e4, h⟩ := st_bind h
    obtain ⟨n1, g5, e5, e6⟩ := st_bind h
    exact lc_copyL (ihp _ _ _ _ _ _ e5 (lc_bunt 0)) (lc_past (ihq _ _ _ _ _ _ e3 (lc_bunt 0)) (lstep e4))
      (lstep e6)
  | done => cases h
  | next laz th =>
    obtain ⟨⟨hed, tel, o⟩, g2, e2, h⟩ := st_bind h
    obtain ⟨ch, ct⟩ := lc_splitL (nex := ⟨laz, th⟩) G (lstep e2)
    obtain ⟨nexh, g3, e3, h⟩ := st_bind h
    have cH := lc_past (nex := ⟨hed, jmp0 o⟩) ch (lstep e3)
    obtain ⟨n2, g4, e4, h⟩ := st_bind h
    obtain ⟨n2', g5, e5, h⟩ := st_bind h
    obtain ⟨n1, g6, e6, e7⟩ := st_bind h
    exact lc_copyL (ihp _ _ _ _ _ _ e6 cH) (lc_past (ihq _ _ _ _ _ _ e4 ct) (lstep e5)) (lstep e7)

/-- `%2`: `callLS` (the indirect call, the dropped pure call, the direct call with or without a
key, `+soft-new` and `+soft-bond` at a soft block). -/
theorem clnS_n2 {p q : Nomm} {info : Option (Bell × Option Noun)} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) :
    ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n2 p q info) := by
  intro msup goal region g g' nex h hg
  rcases info with _ | ⟨b, key⟩
  · simp only [runLCS2, callLS] at h
    obtain ⟨nx, g1, e1, h⟩ := st_bind h
    obtain ⟨⟨out, pro⟩, g2, e2, h⟩ := st_bind h
    obtain ⟨rSub, g3, e3, h⟩ := st_bind h
    obtain ⟨rFol, g4, e4, h⟩ := st_bind h
    obtain ⟨o, g5, e5, h⟩ := st_bind h
    obtain ⟨nf, g6, e6, h⟩ := st_bind h
    obtain ⟨nf', g7, e7, h⟩ := st_bind h
    obtain ⟨ns, g8, e8, e9⟩ := st_bind h
    exact lc_copyL (ihp _ _ _ _ _ _ e8 (lc_reg _ 0)) (lc_past (ihq _ _ _ _ _ _ e6 (lc_reg _ 0)) (lstep e7))
      (lstep e9)
  · -- the tail of a call (`callTailM`) from a clean argument
    have hT : ∀ (nexA : NextL CSet) (s : GenSf (TreapMap mugF)), LAll CleanS nexA.laz →
        callTailM MS env.cod (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup p)
          (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup q) p q nexA region s = some (nex, g') →
        LAll CleanS nex.laz := by
      intro nexA s hA e
      simp only [callTailM, callFqM, lift_S] at e
      obtain ⟨nf, s1, e1, e⟩ := st_bind e
      have cF : LAll CleanS nf.laz := by
        split at e1
        · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e1
          obtain ⟨rfl, rfl⟩ := e1; exact lc_bunt 0
        · exact ihq _ _ _ _ _ _ e1 (lc_bunt 0)
      obtain ⟨nf', s2, e2, e⟩ := st_bind e
      obtain ⟨ns, s3, e3, e4⟩ := st_bind e
      exact lc_copyL (ihp _ _ _ _ _ _ e3 hA) (lc_past cF (lstep e2)) (lstep e4)
    cases hdr : crdDrop (env.pure b) goal
    · cases hnb : memoNeed key (env.need b) with
      | none =>
        exfalso
        clear ihp ihq hT
        cases key with
        | none =>
          rw [memoNeed_none] at hnb
          cases goal with
          | next laz th => simp only [crdDrop] at hdr; simp [runLCS2, callLS, hdr, hnb] at h
          | done => simp [runLCS2, callLS, hnb] at h
          | pick z o => simp [runLCS2, callLS, hnb] at h
        | some k =>
          cases goal with
          | next laz th => simp only [crdDrop] at hdr; simp [runLCS2, callLS, hdr, hnb] at h
          | done => simp [runLCS2, callLS, hnb] at h
          | pick z o => simp [runLCS2, callLS, hnb] at h
      | some bNed =>
        simp only [runLCS2] at h
        rw [callLS_soft_tailK env _ _ p q b key msup goal region bNed hdr hnb g] at h
        obtain ⟨⟨subNed, g2⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨cb, s3⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨na, s4⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
        have cs := needOrdAllocRegs_oa _ _ _ _ e1
        have cA : LAll CleanS na.laz := by
          simp only [softArgS, withSoft] at e3
          exact clnS_arg (nex0 := crdArg subNed cb) (lc_ofSure cs 0) e3
        exact hT na s4 cA h
    · cases goal with
      | next laz th =>
        simp only [crdDrop] at hdr
        simp only [runLCS2, callLS, hdr, if_true] at h
        obtain ⟨nf, g1, e1, h⟩ := st_bind h
        have cF : LAll CleanS nf.laz := by
          split at e1
          · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e1
            obtain ⟨rfl, rfl⟩ := e1; exact lc_bunt 0
          · exact ihq _ _ _ _ _ _ e1 (lc_bunt 0)
        obtain ⟨nf', g2, e2, h⟩ := st_bind h
        obtain ⟨ns, g3, e3, e4⟩ := st_bind h
        exact lc_copyL (ihp _ _ _ _ _ _ e3 (lc_bunt 0)) (lc_past cF (lstep e2)) (lstep e4)
      | done => simp [crdDrop] at hdr
      | pick z o => simp [crdDrop] at hdr

theorem clnS_n11s {tag : Nat} {q : Nomm} {body : Noun} (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n11s tag q body) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  split at h
  · exact ihq _ _ _ _ _ _ h hg
  · obtain ⟨nx, g1, e1, h⟩ := st_bind h
    have S := lc_simpleNext (gcl_next hg) (lstep e1)
    obtain ⟨nx2, g2, e2, h⟩ := st_bind h
    have S2 := lc_pastIf S (lstep e2)
    obtain ⟨ep, g3, e3, h⟩ := st_bind h
    obtain ⟨nf, g4, e4, h⟩ := st_bind h
    have cF := ihq _ _ _ _ _ _ e4 S2
    obtain ⟨nf2, g5, e5, h⟩ := st_bind h
    have cF2 := lc_lazyBound cF (lstep e5)
    obtain ⟨pr, g6, e6, h⟩ := st_bind h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact cF2

theorem clnS_n11d {tag : Nat} {hh q : Nomm} {body : Noun} (ihh : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) hh) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) :
    ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n11d tag hh q body) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  split at h
  · obtain ⟨nf, g1, e1, h⟩ := st_bind h
    have cF := ihq _ _ _ _ _ _ e1 hg
    split at h
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact cF
    · obtain ⟨nf2, g2, e2, h⟩ := st_bind h
      obtain ⟨nt, g3, e3, h⟩ := st_bind h
      exact lc_copyL (ihh _ _ _ _ _ _ e3 (lc_bunt 0)) (lc_past cF (lstep e2)) (lstep h)
  · obtain ⟨nx, g1, e1, h⟩ := st_bind h
    have S := lc_simpleNext (gcl_next hg) (lstep e1)
    obtain ⟨nx2, g2, e2, h⟩ := st_bind h
    have S2 := lc_pastIf S (lstep e2)
    obtain ⟨tk, g3, e3, h⟩ := st_bind h
    obtain ⟨ep, g4, e4, h⟩ := st_bind h
    obtain ⟨nf1, g5, e5, h⟩ := st_bind h
    have cF := ihq _ _ _ _ _ _ e5 S2
    obtain ⟨nf2, g6, e6, h⟩ := st_bind h
    have cF2 := lc_lazyBound cF (lstep e6)
    obtain ⟨pr, g7, e7, h⟩ := st_bind h
    obtain ⟨nt, g8, e8, h⟩ := st_bind h
    exact lc_copyL (ihh _ _ _ _ _ _ e8 (lc_reg _ 0)) cF2 (lstep h)

theorem clnS_mean {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p)
    (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.mean p b q body k) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  split at h
  · cases h
  · obtain ⟨subNed, g1, e1, h⟩ := st_bind h
    have cs := needOrdAllocRegs_oa _ _ _ _ (lstep e1)
    obtain ⟨nx, g2, e2, h⟩ := st_bind h
    have S := lc_simpleNext (gcl_next hg) (lstep e2)
    obtain ⟨nx2, g3, e3, h⟩ := st_bind h
    have S2 := lc_pastIf S (lstep e3)
    obtain ⟨ep, g4, e4, h⟩ := st_bind h
    obtain ⟨nf1, g5, e5, h⟩ := st_bind h
    have cF := ihq _ _ _ _ _ _ e5 S2
    obtain ⟨nf2, g6, e6, h⟩ := st_bind h
    have cF2 := lc_lazyBound cF (lstep e6)
    obtain ⟨pr, g7, e7, h⟩ := st_bind h
    obtain ⟨na, g8, e8, h⟩ := st_bind h
    have cA : LAll CleanS na.laz := by
      split at e8
      · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e8
        obtain ⟨rfl, rfl⟩ := e8; exact lc_ofSure cs 0
      · obtain ⟨_, s9, _, e8⟩ := st_bind e8
        exact clnS_softBond (lc_ofSure cs 0) e8
    obtain ⟨nt, g9, e9, h⟩ := st_bind h
    exact lc_copyL (ihp _ _ _ _ _ _ e9 cA) cF2 (lstep h)

theorem clnS_n12 {p q : Nomm} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n12 p q) := by
  intro msup goal region g g' nex h hg
  simp only [runLCS2] at h
  obtain ⟨nx, g1, e1, h⟩ := st_bind h
  obtain ⟨⟨out, pro⟩, g2, e2, h⟩ := st_bind h
  obtain ⟨rP, g3, e3, h⟩ := st_bind h
  obtain ⟨rR, g4, e4, h⟩ := st_bind h
  obtain ⟨oS, g5, e5, h⟩ := st_bind h
  obtain ⟨np, g6, e6, h⟩ := st_bind h
  obtain ⟨np', g7, e7, h⟩ := st_bind h
  obtain ⟨nr, g8, e8, h⟩ := st_bind h
  exact lc_copyL (ihp _ _ _ _ _ _ e8 (lc_reg _ 0)) (lc_past (ihq _ _ _ _ _ _ e6 (lc_reg _ 0)) (lstep e7))
    (lstep h)

/-! ### `%6` -/

section six
variable {msup : Option Nomm} {p q r : Nomm} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) (ihr : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) r)
include ihp ihq ihr

theorem clnS_sixFork {laz : Lazy CSet} {th : Jmp} {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    {nex : NextL CSet} (hc : LAll CleanS laz)
    (h : sixNextForkCS env.cod (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup p) (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup q) (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup r) p laz th region s = some (nex, s')) :
    LAll CleanS nex.laz := by
  simp only [sixNextForkCS] at h
  obtain ⟨rc, s1, e1, h⟩ := st_bind h
  obtain ⟨⟨n0, n1⟩, s2, e2, h⟩ := st_bind h
  obtain ⟨c0, c1⟩ := lc_forkL (nex := ⟨laz, th⟩) hc (lstep e2)
  obtain ⟨rid, s3, e3, h⟩ := st_bind h
  obtain ⟨cb, s4, e4, h⟩ := st_bind h
  obtain ⟨x1, s5, e5, h⟩ := st_bind h
  have d1 := ihr _ _ _ _ _ _ e5 c1
  obtain ⟨cw, s6, e6, h⟩ := st_bind h
  obtain ⟨x0, s7, e7, h⟩ := st_bind h
  have d0 := ihq _ _ _ _ _ _ e7 c0
  obtain ⟨⟨lz, yes, nuh⟩, s8, e8, h⟩ := st_bind h
  have cl := lc_sect d0 d1 (lstep e8)
  obtain ⟨lz2, s9, e9, h⟩ := st_bind h
  have cl2 := lc_liftPastFork cl (lstep e9)
  obtain ⟨o, s10, e10, h⟩ := st_bind h
  obtain ⟨lz3, s11, e11, h⟩ := st_bind h
  have cl3 := clnS_lazyShut cl2 e11
  obtain ⟨nc, s12, e12, h⟩ := st_bind h
  exact lc_copyL (ihp _ _ _ _ _ _ e12 (lc_reg _ 0)) cl3 (lstep h)

theorem clnS_sixSimple {laz : Lazy CSet} {th : Jmp} {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    {nex : NextL CSet} (hc : LAll CleanS laz)
    (h : sixNextSimpleCS env.cod (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup p) (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup q) (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup r) p laz th region s = some (nex, s')) :
    LAll CleanS nex.laz := by
  have hs : CleanS laz.sure := by obtain ⟨s, f, b⟩ := laz; exact hc.1
  simp only [sixNextSimpleCS] at h
  obtain ⟨o0, s1, e1, h⟩ := st_bind h
  obtain ⟨o1, s2, e2, h⟩ := st_bind h
  obtain ⟨⟨t0, t1⟩, s3, e3, h⟩ := st_bind h
  obtain ⟨c0, c1⟩ := cs_forkSure' hs (lstep e3)
  obtain ⟨rid, s4, e4, h⟩ := st_bind h
  obtain ⟨cb, s5, e5, h⟩ := st_bind h
  obtain ⟨x1, s6, e6, h⟩ := st_bind h
  have d1 := ihr _ _ _ _ _ _ e6 c1
  obtain ⟨cw, s7, e7, h⟩ := st_bind h
  obtain ⟨x0, s8, e8, h⟩ := st_bind h
  have d0 := ihq _ _ _ _ _ _ e8 c0
  obtain ⟨⟨lz, yes, nuh⟩, s9, e9, h⟩ := st_bind h
  have cl := lc_sect d0 d1 (lstep e9)
  obtain ⟨lz2, s10, e10, h⟩ := st_bind h
  have cl2 := lc_liftPastFork cl (lstep e10)
  obtain ⟨nc, s11, e11, h⟩ := st_bind h
  have cC := ihp _ _ _ _ _ _ e11 trivial
  simp only [withSoft] at h
  split at h
  · exact lc_copyL cC cl2 (lstep h)
  · obtain ⟨o, s12, e12, h⟩ := st_bind h
    obtain ⟨lz3, s13, e13, h⟩ := st_bind h
    exact lc_copyL (first := ⟨nc.laz, jmp0 o⟩) cC (clnS_lazyShut cl2 e13) (lstep h)

theorem clnS_sixNext : ∀ (fuel : Nat) (laz : Lazy CSet) (th : Jmp) (region : List Nat)
    (s s' : GenSf (TreapMap mugF)) (nex : NextL CSet),
    sixNextLCS env.cod snd (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup p) (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup q) (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup r) p q r fuel laz th region s = some (nex, s') →
      LAll CleanS laz → LAll CleanS nex.laz
  | 0, laz, th, region, s, s', nex, h, _ => by simp [sixNextLCS] at h
  | fuel + 1, laz, th, region, s, s', nex, h, hc => by
    cases hl : leap laz q r with
    | none => simp only [sixNextLCS, hl] at h; cases h
    | some x =>
      cases x with
      | some y =>
        obtain ⟨rest, bys⟩ := y
        simp only [sixNextLCS, hl] at h
        obtain ⟨n1, s1, e1, h⟩ := st_bind h
        obtain ⟨cr, cb⟩ := lc_leap hc hl
        exact lc_copyAll bys n1 _ _ nex (clnS_sixNext fuel rest th region s s1 n1 e1 cr) cb (lstep h)
      | none =>
        simp only [sixNextLCS, hl] at h
        split at h
        · simp only [withSoft] at h
          split at h
          · obtain ⟨⟨out, pro⟩, s1, e1, h⟩ := st_bind h
            exact clnS_sixNext fuel _ _ region s1 s' nex h (lc_reg _ 0)
          · exact clnS_sixFork ihp ihq ihr hc h
        · exact clnS_sixSimple ihp ihq ihr hc h

end six

theorem clnS_n6 {p q r : Nomm} (ihp : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) p) (ihq : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) q) (ihr : ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) r) :
    ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) (Nomm.n6 p q r) := by
  intro msup goal region g g' nex h hg
  cases goal
  case next laz th =>
    simp only [runLCS2] at h
    exact clnS_sixNext ihp ihq ihr 3 laz th region g g' nex h hg
  all_goals
    simp only [runLCS2] at h
    obtain ⟨nex1, g1, e1, h⟩ := st_bind h
    have c1 := ihr _ _ _ _ _ _ e1 hg
    obtain ⟨nex0, g2, e2, h⟩ := st_bind h
    have c0 := ihq _ _ _ _ _ _ e2 hg
    obtain ⟨yes, g3, e3, h⟩ := st_bind h
    obtain ⟨nuh, g4, e4, h⟩ := st_bind h
    obtain ⟨_, g5, e5, h⟩ := st_bind h
    obtain ⟨_, g6, e6, h⟩ := st_bind h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨lazy, g7, e7, h⟩ := st_bind h
    have cl := lc_liftPastFork (lz := Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [])
      ⟨trivial, ⟨walkP_of_lall _ c0, walkP_of_lall _ c1, trivial⟩, trivial⟩ (lstep e7)
    obtain ⟨nexC, g8, e8, h⟩ := st_bind h
    have cC := ihp _ _ _ _ _ _ e8 trivial
    simp only [withSoft] at h
    split at h
    · exact lc_copyL cC cl (lstep h)
    · obtain ⟨o, g9, e9, h⟩ := st_bind h
      obtain ⟨lz, g10, e10, h⟩ := st_bind h
      exact lc_copyL (first := ⟨nexC.laz, jmp0 o⟩) cC (clnS_lazyShut cl e10) (lstep h)

end cases

/-- **Every run of the soft `+run` keeps the sure needs clean**, at every nomm (no class
premise), every `env`, `snd` and state. -/
theorem cln_allS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (n : Nomm), ClnFor (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd) n
  | Nomm.cons p q => clnS_cons (cln_allS2 env snd p) (cln_allS2 env snd q)
  | Nomm.n0 ax => clnS_n0 ax
  | Nomm.n1 k => clnS_n1 k
  | Nomm.n2 p q _ => clnS_n2 (cln_allS2 env snd p) (cln_allS2 env snd q)
  | Nomm.n3 p => clnS_n3 (cln_allS2 env snd p)
  | Nomm.n4 p => clnS_n4 (cln_allS2 env snd p)
  | Nomm.n5 p q => clnS_n5 (cln_allS2 env snd p) (cln_allS2 env snd q)
  | Nomm.n6 p q r => clnS_n6 (cln_allS2 env snd p) (cln_allS2 env snd q) (cln_allS2 env snd r)
  | Nomm.n7 p q => clnS_n7 (cln_allS2 env snd p) (cln_allS2 env snd q)
  | Nomm.n10 _ v q => clnS_n10 (cln_allS2 env snd v) (cln_allS2 env snd q)
  | Nomm.n11s _ q _ => clnS_n11s (cln_allS2 env snd q)
  | Nomm.n11d _ h q _ => clnS_n11d (cln_allS2 env snd h) (cln_allS2 env snd q)
  | Nomm.n12 p q => clnS_n12 (cln_allS2 env snd p) (cln_allS2 env snd q)
  | Nomm.mean p _ q _ _ => clnS_mean (cln_allS2 env snd p) (cln_allS2 env snd q)

/-- **`NormRun` of the soft run, at every nomm and start state**: the `%done` run's lazy need
has no `[%pair [%none ~] [%none ~]]` in any sure need. -/
theorem normRun_s2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (s0 : GenSf (TreapMap mugF)) (nm : Nomm) :
    NormRun (runLCS2 env snd) s0 nm := fun nex g1 hr =>
  walkP_mono (fun _ s hs => ordNormal_of_clean s.ned hs) 0 nex.laz
    (cln_allS2 env snd nm _ _ _ _ _ _ hr trivial)

/-- **The collapse of the `%done` run of `runLCS2` is in the author's normal form** (track W9):
every sure need of the run is (`cln_allS2`, `CleanS` = `OrdAlloc` of the shape), and
`+shape-collapse` keeps it (`shapeColT_ordAlloc`).  So `+need-ord-alloc-regs` accepts it. -/
theorem shapeColT_ordAlloc_s2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {s0 : GenSf (TreapMap mugF)} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] s0 = some (nex, g1))
    {cape : Cape} {ord : NeedOrd} (hcol : shapeColT nex.laz cape = some ord) : OrdAlloc ord :=
  shapeColT_ordAlloc hcol (l2i_normal (fun _ _ => ordAlloc_uniOrd) 0 nex.laz
    (walkP_mono (fun _ s hs => hs) 0 nex.laz (cln_allS2 env snd nm _ _ _ _ _ _ hr trivial)))

/-- **The normality `shapeColT_some` asks**, at the `%done` run of `runLCS2`. -/
theorem l2i_allN_s2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {s0 : GenSf (TreapMap mugF)} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] s0 = some (nex, g1)) :
    I1.AllN (fun s => ordNormal s = true) (l2i nex.laz) :=
  l2i_normal (fun _ _ => ordNormal_uniOrd) 0 nex.laz (normRun_s2 env snd s0 nm nex g1 hr)

/-! ## The crash point of `+inter1-to-inter2` (track W4, aim 3)

The invariant that keeps axis `0` out is `GInv`'s (`LInv`: no look at `0` in any sure need of the
goal's lazy need), the one `entry_lok` reads on the class with `%6`: every arm keeps it because
`%0 0` bombs and no `%10` of the nomm has axis `0` (`NoAx0`).  For `runLCS2` it is the `GRes` half of
`comp_run_softChain2` (the soft chain class `SoftChainOk2`, which has `NoAx0`: `noAx0_softChain`).
From it: `+inter1-to-inter2` answers (`i12_some_ginv`), `+sure-of` of the root answers
(`sureOf_some_ginv`), and with `l2i_allN_s2` the collapse to its fixed point answers
(`shapeColT_some_s2`). -/

/-- No look at `0` in the lazy need: `+inter1-to-inter2` answers. -/
theorem i12_some_ginv {g1 : Gen (TreapMap mugF)} {nex : NextL CSet} (hG : GInv g1 nex.goal) (cape : Cape) :
    (i12 cape (l2i nex.laz)).isSome := by
  simp only [NextL.goal, GInv] at hG
  exact i12_some cape _ (l2i_lokOk 0 nex.laz (lall_mono (fun s h => h.1) hG.1.1))

/-- No look at `0` in the root: `+sure-of` answers. -/
theorem sureOf_some_ginv {g1 : Gen (TreapMap mugF)} {nex : NextL CSet} (hG : GInv g1 nex.goal) (cape : Cape) :
    ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur := by
  simp only [NextL.goal, GInv] at hG
  have hl := lall_mono (fun s h => h.1) hG.1.1
  obtain ⟨⟨sr, fk, bd⟩, th⟩ := nex
  exact sureOf_some cape sr.lok hl.1 _

/-- **The collapse of the `%done` run of `runLCS2` answers** where its result has the invariant:
normal (`l2i_allN_s2`, a theorem) and no look at `0` (`i12_some_ginv`). -/
theorem shapeColT_some_s2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {s0 : GenSf (TreapMap mugF)} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] s0 = some (nex, g1))
    (hG : GInv g1.g nex.goal) (cape : Cape) : (shapeColT nex.laz cape).isSome :=
  shapeColT_some (i12_some_ginv hG cape) (l2i_allN_s2 hr)

end Compiler
end Formalization

#check @Formalization.Compiler.i12_some_ginv
#check @Formalization.Compiler.sureOf_some_ginv
#check @Formalization.Compiler.shapeColT_some_s2
#print axioms Formalization.Compiler.shapeColT_some_s2
#check @Formalization.Compiler.cln_allS2
#check @Formalization.Compiler.normRun_s2
#check @Formalization.Compiler.l2i_allN_s2
#print axioms Formalization.Compiler.cln_allS2
#print axioms Formalization.Compiler.l2i_allN_s2
