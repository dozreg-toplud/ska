import lemmas.Ska.RawInvCLKUKey
import lemmas.Ska.RawInvCLKURunM
import lemmas.Ska.SccLoopSoftEq
import lemmas.Ska.RunAsserts
import lemmas.Ska.RawStCases
import lemmas.Ska.RawInvCLRunLD

/-!
# The whole-subject run's own steps at a measure (track U2, 2026-12-07)

`runLCH env snd true` (`+compile-unary`'s run) is the second instance of the run calculus
(`RawInvCLKU*`): its shared cases are the texts `consG`, `n3G`, ... at the identity lift, whose count
lemmas (`kur_consG`, ...) are generic.  Its own steps are read here, at every measure `D` (`DAx`):

* **`kur_ofSimS`** (`RawInvCLKUKey.lean`; U2's `kurT_ofSimS`, there since track U4): a count of a soft step,
  its pre, post and invariant read on the `Gen` part, is the count of every `CM` step it simulates (`SimS`, from the empty soft map).  So the
  soft run's lemmas count the `CM` steps they simulate: `+kerf` with its register out (`kur_kerfReg`,
  from `kurs_kerfS`), `+collapse-lazy-atom` with its `+forl` label (`kur_collapseForl`, from
  `KUStepsGS.collapseK`), the `%6` tail `finM` (`kur_finM`, from `kurs_finS`; `finS_sim`).
* The direct call with `mono` `&` (`callPathDM`), which the soft run never makes: `+mono-try-call`'s
  loop (`kur_monoTryLoopD`: each register of the need defined once), the call blocks
  (`kur_monoBlocksD`: the goal's tree consumed by `+kerf`, the kerned register defined by the merge
  block, the fresh `sub-pes` out), **`kur_callPathDM`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Soft counts read on `CM` -/

/-! ## The invariant through the simulation (track U3)

A soft lemma at a stack family `IG` reads on `CM` at `IG` at the empty soft map (`kur_ofSimS`).  The
soft lemmas with sub-runs (`kurs_callLS`, `kurs_sixNext`, `kurs_meanS`) ask the sub-runs at EVERY soft
state, where a lifted `CM` run knows `IG` only at the empty soft map; they are taken at
`SoftNE s ∨ IG Gs s` (`KUStepsGS.or`, `GFam.or`, `kurRG_liftS`): a non-empty soft map stays non-empty
(`kuStepsIS_ne`).  The steps of `KUStepsG` read on `CM` at the identity lift: `KUStepsG.ofLiftS`,
`GFam.ofGen`. -/

/-- **The soft map is not empty.** -/
def SoftNE (s : GenSf Map) : Prop := s.soft ≠ HoonMap.empty

theorem softNE_put (g : Comp.Gen Map) (sf : Map SoftCall) (o : Nat) (c : SoftCall) :
    SoftNE (⟨g, HoonMap.put sf o c⟩ : GenSf Map) := fun h => by
  have := congrArg (fun m => HoonMap.get m o) h
  simp [HoonMap.get_put, HoonMap.get_empty] at this

theorem softNE_liftS {α : Type} {m : CM Map α} {s s' : GenSf Map} {x : α} (e : liftS m s = some (x, s')) (h : SoftNE s) :
    SoftNE s' := by
  unfold SoftNE; rw [(liftS_run e).2]; exact h

/-- An empty soft map is `GenSf.ofGen` of its `Gen` part. -/
theorem ofGen_of_not_softNE {s : GenSf Map} (h : ¬ SoftNE s) : s = GenSf.ofGen s.g := by
  cases s; simp only [SoftNE, Classical.not_not] at h; subst h; rfl

/-- **A non-empty soft map stays non-empty** at the soft run's steps: the writes put an entry. -/
theorem kuStepsIS_ne : KUStepsIS S Map (SoftNE (Map := Map)) where
  neutral _ _ := fun _ _ _ _ e i _ => softNE_liftS e i
  forl _ _ _ := fun _ _ _ _ e i _ => softNE_liftS e i
  ask _ s _ _ _ _ _ _ _ := softNE_put _ _ _ _
  new s _ _ _ _ _ := softNE_put _ _ _ _
  move _ s _ _ _ _ _ _ _ := softNE_put _ _ _ _
  pot := softPot_nil

theorem kuForkI_ne : KUForkI S Map GenSf.g (fun m => liftS m) (SoftNE (Map := Map)) :=
  ⟨fun _ _ _ _ _ _ e i _ => softNE_liftS e i, fun _ _ _ _ _ _ _ _ e i _ => softNE_liftS e i,
    fun _ _ _ _ _ _ _ _ _ _ _ e i _ => softNE_liftS e i⟩

/-- `KeepI` of a disjunction, case by case. -/
theorem keepI_or {σ α : Type} {π : σ → Comp.Gen Map} {A I P : σ → Prop} {ri : List Nat} {m : StateT σ Option α}
    {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat} {JA J : α → σ → Prop} (ha : KeepI π A P ri m D X JA)
    (hi : KeepI π I P ri m D X J) : KeepI π (fun s => A s ∨ I s) P ri m D X (fun x s => JA x s ∨ J x s) :=
  fun s x s' p e h gx => h.imp (fun a => ha s x s' p e a gx) (fun i => hi s x s' p e i gx)

/-- **A field in `MsAt`'s form at a disjunction** (track CU8): the `A` half by the old field at `noD`; the other
half where `A` fails, so its state fact `q` comes from `¬ A s` (`hq`); the result's state fact is trivial (`msT`). -/
theorem msAt_or {Γ α : Type} {A I P Pa Pi : GenSf Map → Prop} {ri : List Nat} {m : StateT (GenSf Map) Option α}
    {X : GenSf Map → List Nat} {J : α → GenSf Map → Prop} {Ms : Option (GenSf Map → Prop)}
    {Dl : Option (Comp.Gen Map → Nat → Nat)} {Sm : Bool} {R : List (Lazy S)} {Gs : List (GEl S Γ)}
    (ha : KeepI GenSf.g A Pa ri m noD X (fun _ => A))
    (hi : MsAt Ms Dl Sm R Gs fun D => KeepI GenSf.g I (fun s => SqSel Ms s (Pi s)) ri m D X J)
    (hq : ∀ q, Ms = some q → ∀ s, ¬ A s → q s) (hPa : ∀ s, P s → Pa s := by exact fun _ h => h)
    (hPi : ∀ s, ¬ A s → P s → Pi s := by exact fun _ _ h => h) :
    MsAt (msT Ms) Dl Sm R Gs fun D =>
      KeepI GenSf.g (fun s => A s ∨ I s) (fun s => SqSel (msT Ms) s (P s)) ri m D X (fun x s => A s ∨ J x s) := by
  cases Ms with
  | none =>
    intro s x s' p e i gx
    by_cases a : A s
    · exact Or.inl (ha s x s' (hPa s p) e a gx)
    · exact Or.inr (hi s x s' (hPi s a p) e (i.resolve_left a) gx)
  | some q =>
    intro D hT s x s' p e i gx
    by_cases a : A s
    · exact Or.inl ((keepI_ofNoD (D := D) (X := X) ha) s x s' (hPa s p.2) e a gx)
    · exact Or.inr (hi D hT s x s' ⟨hq q rfl s a, hPi s a p.2⟩ e (i.resolve_left a) gx)

/-- **The state fact of `Ms` holds at the empty soft map** (track CU8): what the unary run needs of a bundle in
`MsAt`'s form (it reads the soft steps at `SoftNE ∨ IG`, `KUStepsGS.orNE`, and at `GenSf.ofGen g`).  A class, so that
the run lemmas keep their positional callers; instances at the default `none` and at "the soft map is empty". -/
class MsU (Ms : Option (GenSf Map → Prop)) : Prop where
  emp : ∀ q, Ms = some q → ∀ s : GenSf Map, ¬ SoftNE s → q s

instance msU_none : MsU (Map := Map) Option.none := ⟨fun _ e => by cases e⟩

instance msU_empty : MsU (Map := Map) (some fun s => ¬ SoftNE s) := ⟨fun q e s h => by cases e; exact h⟩

/-- The state fact of `Ms` read on `CM` (`KUStepsG.ofLiftS`'s `Ms`) holds at every `Gen`: the soft map is empty. -/
theorem MsU.map {Ms : Option (GenSf Map → Prop)} [h : MsU Ms] (q' : Comp.Gen Map → Prop)
    (e : Ms.map (fun q (g : Comp.Gen Map) => q (GenSf.ofGen g)) = some q') (g : Comp.Gen Map) : q' g := by
  cases Ms with
  | none => cases e
  | some q =>
    have e' := Option.some.inj e
    subst e'
    exact h.emp q rfl (GenSf.ofGen g) fun hn => hn rfl

/-- **The environment with no ring** (track U9): every jet ring dropped.  The unary run kind reads its environment
through it (`runKH`), so that every run of the kind is one `kur_runH` counts (it asks no ring); at a ring-free
environment it is the environment (`noRing_eq`). -/
def noRing (env : CallEnv) : CallEnv := { env with ring := fun _ => Option.none }

theorem noRing_eq {env : CallEnv} (hr : ∀ b, env.ring b = Option.none) : noRing env = env := by
  cases env; simp only [noRing, CallEnv.mk.injEq, and_true, true_and]; funext b; exact (hr b).symm

/-- **The unary run kind** (track U4): `+compile-unary`'s run `runLCH env snd &` lifted into the soft run, the
branch runs of its `%6` arms (`SixHist`, `SixRuns` at `runKH`).  Track U9: at the environment with no ring
(`noRing`; the whole-subject run has none, `downPar_luFin`'s `hr`), so its run facts are theorems of the calculus
(`kur_runH`) at every environment. -/
abbrev runKH : SixRunK S Map := fun env snd sup q goal region =>
  liftS (runLCH (S := S) (Map := Map) (noRing env) snd true sup q goal region)

/-- At a ring-free environment the unary run kind is the whole-subject run lifted (track U9). -/
theorem runKH_eq {env : CallEnv} (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (sup : Option Nomm) (q : Nomm) :
    (fun goal region => liftS (runLCH (S := S) (Map := Map) env snd true sup q goal region)) = runKH env snd sup q := by
  show _ = fun goal region => liftS (runLCH (S := S) (Map := Map) (noRing env) snd true sup q goal region)
  rw [noRing_eq hr]

/-- **The soft map at `+sect` of a whole-subject `%6` arm is the arm's start's** (track U4): every step of the
arm's run is lifted (`SixHist` at `runKH`). -/
theorem soft_sixHistH {laz : Lazy S} {th : Jmp} {s0 : GenSf Map} {l0 l1 : Lazy S} {th0 th1 : Jmp} {nex0 nex1 : NextL S}
    {rb : List Nat} {cb cw : Map (Nat × List Nat)} {s : GenSf Map}
    (H : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s runKH) : s.soft = s0.soft := by
  obtain ⟨-, -, s2, s3, s4, rid, env, snd, sup, q, r, hf, e2, -, -, e4, -, e6, -⟩ := H
  have h2 : s2.soft = s0.soft := by
    rcases hf with ⟨rc, s1, e0, e1⟩ | ⟨o0, o1, sp, ef, -⟩
    · rw [(liftS_run e1).2, (liftS_run e0).2]
    · unfold forkSureO at ef
      obtain ⟨a0, t1, f1, ef⟩ := sbind_some ef
      obtain ⟨a1, t2, f2, ef⟩ := sbind_some ef
      obtain ⟨sp', t3, f3, ef⟩ := sbind_some ef
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at ef
      obtain ⟨-, rfl⟩ := ef
      rw [(liftS_run f3).2, (liftS_run f2).2, (liftS_run f1).2]
  rw [(liftS_run (m := runLCH (noRing env) snd true sup q (CGoalL.next l0 th0) rb) e6).2,
    (liftS_run (m := runLCH (noRing env) snd true sup r (CGoalL.next l1 th1) rb) e4).2, (liftS_run e2).2, h2]

/-- `SoftNE` from the arm's start to `+sect` (track U4: `KUStepsGS.or`'s `hA` at `True`, `runKH`). -/
theorem softNE_sixHistH (laz : Lazy S) (th : Jmp) (s0 : GenSf Map) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex0 nex1 : NextL S)
    (rb : List Nat) (cb cw : Map (Nat × List Nat)) (s : GenSf Map)
    (H : True → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s runKH) (h : SoftNE s0) : SoftNE s := by
  unfold SoftNE; rw [soft_sixHistH (H trivial)]; exact h

/-- `SoftNE` from a branch start to `+sect` (track CU1: `KUStepsGS.or`'s `hA'`, `runKH`): the branch runs are lifted. -/
theorem softNE_ofBranch (laz : Lazy S) (th : Jmp) (s0 : GenSf Map) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex0 nex1 : NextL S)
    (rb : List Nat) (cb cw : Map (Nat × List Nat)) (s : GenSf Map)
    (H : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s runKH (some fun s3 s4 => SoftNE s3 ∨ SoftNE s4)) :
    SoftNE s := by
  obtain ⟨-, -, s2, s3, s4, rid, env, snd, sup, q, r, ⟨hf, e2, -, -, e4, -, e6, -⟩, hb⟩ := H
  have h6 : s.soft = s4.soft := (liftS_run (m := runLCH (noRing env) snd true sup q (CGoalL.next l0 th0) rb) e6).2
  have h4 : s4.soft = s3.soft := (liftS_run (m := runLCH (noRing env) snd true sup r (CGoalL.next l1 th1) rb) e4).2
  unfold SoftNE at hb ⊢
  rcases hb with h | h
  · rw [h6, h4]; exact h
  · rw [h6]; exact h

/-! ### The calculus' switches read through (track C16)

The fields of `KUStepsGS` asked only at a ghost law (`HgOn`, `PdOn`) or above a floor (`DlSel`) map under an
implication; `+soft-new`, `+soft-bond` and `tailBondS` keep a soft map that is not empty. -/

theorem HgOn.map {Γ : Type} {Hg : Option (Γ → Pole → Γ)} {X Y : Prop} (h : HgOn Hg X) (f : X → Y) : HgOn Hg Y := by
  cases Hg
  · trivial
  · exact f h

theorem hgOn_of {Γ : Type} {Hg : Option (Γ → Pole → Γ)} {X : Prop} (h : X) : HgOn Hg X := by
  cases Hg
  · trivial
  · exact h

theorem PdOn.map {Γ : Type} {Pd : Option (Γ → Nat → Γ)} {X Y : Prop} (h : PdOn Pd X) (f : X → Y) : PdOn Pd Y := by
  cases Pd
  · trivial
  · exact f h

/-- **`tailBondS` keeps a soft map that is not empty** (track C16: the `SoftNE` half of `prolBond`, `KUStepsGS.or`). -/
theorem softNE_tailBondS {b : Blob} {c : Option SoftCall} {sur : Sure S} {region : List Nat} {s s' : GenSf Map}
    {x : NextL S} (e : tailBondS (Map := Map) b c sur region s = some (x, s')) (h : SoftNE s) : SoftNE s' := by
  unfold tailBondS at e
  obtain ⟨o, s1, e1, e⟩ := sbind_some e
  obtain ⟨u, s2, e2, e⟩ := sbind_some e
  have h2 : SoftNE s2 := by
    cases c with
    | none =>
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨-, rfl⟩ := e2
      exact softNE_liftS e1 h
    | some en =>
      simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨-, rfl⟩ := e2
      exact softNE_put _ _ _ _
  unfold withSoft at e
  dsimp only at e
  split at e
  · unfold SoftNE
    unfold Comp.softBond at e
    obtain ⟨_, _, _, e⟩ := sbind_some e
    obtain ⟨_, _, _, e⟩ := sbind_some e
    obtain ⟨_, _, _, e⟩ := sbind_some e
    obtain ⟨_, _, _, e⟩ := sbind_some e
    obtain ⟨c, -, he⟩ := Option.map_eq_some_iff.mp e
    cases he
    exact softNE_put _ _ _ _
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact h2

/-- **The epilogue's history at `SoftNE ∨ I` is one at `I` where the soft map is empty** (track C16: the `IG` half of
`prolBond`, `KUStepsGS.or`): the history's steps are lifted (`runKH`), so the soft map at its start is the one at its
end. -/
theorem epilHist_orNE {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop} {c : Option SoftCall} {s : GenSf Map}
    (h : EpilHist (fun Gs s => SoftNE s ∨ I Gs s) runKH c s) (hn : ¬ SoftNE s) : EpilHist I runKH c s := by
  intro e he a body ha
  obtain ⟨l, t, R0, γ0, Gs0, s0, s1, s2, ops, env, snd, sup, q, region, x1, x2, h0, ht, e1, e2, e3⟩ := h e he a body ha
  refine ⟨l, t, R0, γ0, Gs0, s0, s1, s2, ops, env, snd, sup, q, region, x1, x2, h0.resolve_left fun h0' => hn ?_, ht, e1, e2, e3⟩
  unfold SoftNE at h0' ⊢
  rw [(liftS_run e3).2, (liftS_run (m := runLCH (noRing env) snd true sup q (CGoalL.next l (jmp0 a)) region) e2).2,
    (liftS_run e1).2]
  exact h0'

/-- **The frame law has a sub-run ghost at every caller ghost** (track C16): `GFam.or` enters a sub-run from `A`,
where `IG`'s `enter` is not available, at a ghost with the frame predicate `Fr` related to the caller's by the law
`Fl`.  An instance at the default `Fl = none` at every `Fr` (`frAnd_inh`), and at a reflexive law with no frame
predicate (`flInh_refl`: the level family's equality).  A class, so that the run lemmas that take it keep their
positional callers. -/
class FlInh {Γ : Type} (Fr : Option (FrP Γ)) (Fl : Option (Γ → Γ → Prop)) : Prop where
  inh : ∀ γ0 : Γ, ∃ γ, FrAnd Fr γ (FlAnd Fl γ0 γ True)

instance flInh_none {Γ : Type} {Fr : Option (FrP Γ)} : FlInh Fr Option.none :=
  ⟨fun γ0 => frAnd_inh γ0 fun _ => trivial⟩

theorem flInh_refl {Γ : Type} {r : Γ → Γ → Prop} (h : ∀ γ, r γ γ) : FlInh Option.none (some r) :=
  ⟨fun γ0 => ⟨γ0, h γ0, trivial⟩⟩

theorem FlAnd.or {Γ : Type} {Fl : Option (Γ → Γ → Prop)} {γ0 γ : Γ} {X Y : Prop} (h : FlAnd Fl γ0 γ (X ∨ Y)) :
    X ∨ FlAnd Fl γ0 γ Y := by
  cases Fl with
  | none => exact h
  | some _ => exact h.2.imp id fun y => ⟨h.1, y⟩

section Or
variable {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Rq : Map SoftCall → List Nat}
  {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hr : Prop} {Rk : SixRunK S Map} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
  {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool}
  {Dl : Option (Comp.Gen Map → Nat → Nat)} {Fk : Bool} {Cs : Bool}

/-- **A bundle that reads no history** (`Hr = False`) is one at every `Hr` and run kind `Rk` (track U4: the
pre of `+sect` is not used). -/
theorem KUStepsGS.toHr {I : List (GEl S Γ) → GenSf Map → Prop} (Kg : KUStepsGS S Map I Rq Ck (Pd := Pd)) :
    KUStepsGS S Map I Rq Ck Hr Rk (Pd := Pd) :=
  { Kg with sect := fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 i0 s x s' _ e i gx =>
      Kg.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 i0 s x s' (fun h => h.elim) e i gx }

/-- **The steps at `A ∨ IG`**: `A` a state invariant the steps keep (a constant family), `IG` a family.  Track U4:
`+sect` reads `IG` at the arm's start `s0`, so `A` must go from `s0` to `+sect` along the arm's run (`hA`).  Track C14: at `Kg`'s switch `Sm` (`KUStepsG.ofLiftS`, `kur_kerfReg`,
`kur_collapseForl`, `kur_finM` alike).  Track C16: at `Kg`'s op class `Op`, ghost laws `Hg`, `Ac`, narrowing switch
`Nr` and floor `Dl` (`A`'s steps `Ka` at the defaults: the hint pair's blocks are its `hop` and `tail`, `%4`'s block its
`tail`, `prolBond`'s combined step kept by `hB`).  Track CU8 (CALC-MS): at `Kg`'s `Ms`: the fields in `MsAt`'s form
are read where `A` fails, which gives the state fact (`hMs`, `msAt_or`); the result is at the trivial fact `msT Ms`. -/
theorem KUStepsGS.or {A : GenSf Map → Prop} (Ka : KUStepsGS (Γ := Γ) S Map (fun _ => A) Rq)
    {Ms : Option (GenSf Map → Prop)}
    (Kg : KUStepsGS S Map IG Rq Ck Hr Rk false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms))
    (hA : ∀ (laz : Lazy S) (th : Jmp) (s0 : GenSf Map) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex0 nex1 : NextL S)
      (rb : List Nat) (cb cw : Map (Nat × List Nat)) (s : GenSf Map),
      (Hr → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk) → A s0 → A s)
    (hA' : ∀ (laz : Lazy S) (th : Jmp) (s0 : GenSf Map) (l0 l1 : Lazy S) (th0 th1 : Jmp) (nex0 nex1 : NextL S)
      (rb : List Nat) (cb cw : Map (Nat × List Nat)) (s : GenSf Map),
      SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some fun s3 s4 => A s3 ∨ A s4) → A s)
    (hB : HgOn Hg (∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (region : List Nat) (s s' : GenSf Map) (x : NextL S),
      tailBondS (Map := Map) b c sur region s = some (x, s') → A s → A s') := by exact trivial)
    (hE : HgOn Hg (Hr → ∀ (c : Option SoftCall) (s : GenSf Map), EpilHist (fun Gs s => A s ∨ IG Gs s) Rk c s → ¬ A s →
      EpilHist IG Rk c s) := by exact trivial)
    (hMs : ∀ q, Ms = some q → ∀ s, ¬ A s → q s := by exact fun _ e => nomatch e)
    (hEm : ∀ q, Ms = some q → ∀ (b : Blob) (s : GenSf Map) (o : Nat) (s' : GenSf Map),
      liftS (emit b : CM Map Nat) s = some (o, s') → A s → A s' := by exact fun _ e => nomatch e) :
    KUStepsGS S Map (fun Gs s => A s ∨ IG Gs s) Rq Ck Hr Rk false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs)
      (Ms := msT Ms) where
  past cod nex nom region R γ Gs hj := keepI_or (Ka.past cod nex nom region R γ Gs hj) (Kg.past cod nex nom region R γ Gs hj)
  copy first second R γ Gs hj := keepI_or (Ka.copy first second R γ Gs hj) (Kg.copy first second R γ Gs hj)
  tail b sur rs G R γ Gs ri hb hj hd := keepI_or (Ka.tail b sur rs G R γ Gs ri hb.par hj nofun) (Kg.tail b sur rs G R γ Gs ri hb hj hd)
  same Gs := ⟨fun hc hr => keepI_or ((Ka.same Gs).neutral hc.ncr hr) ((Kg.same Gs).neutral hc hr), fun h => h.elim⟩
  forl r o reg tst rs laz th R γ Gs ri hth ht := by
    cases Cs with
    | false =>
      exact keepI_or (Ka.forl r o reg tst rs laz th R γ Gs ri hth fun q y n => ⟨(ht q y n).1.par, (ht q y n).2⟩)
        (Kg.forl r o reg tst rs laz th R γ Gs ri hth ht)
    | true => exact trivial
  split nex R γ Gs hj := keepI_or (Ka.split nex R γ Gs hj) (Kg.split nex R γ Gs hj)
  into nex axe R γ Gs hj := keepI_or (Ka.into nex axe R γ Gs hj) (Kg.into nex axe R γ Gs hj)
  simpleNext goal R γ Gs hg := keepI_or (Ka.simpleNext goal R γ Gs hg) (Kg.simpleNext goal R γ Gs hg)
  pastIf snd nex nom region R γ Gs hj :=
    keepI_or (Ka.pastIf snd nex nom region R γ Gs hj) (Kg.pastIf snd nex nom region R γ Gs hj)
  lazyBound nex region R γ Gs hj := keepI_or (Ka.lazyBound nex region R γ Gs hj) (Kg.lazyBound nex region R γ Gs hj)
  copyAll nex bys R γ Gs hj := keepI_or (Ka.copyAll nex bys R γ Gs hj) (Kg.copyAll nex bys R γ Gs hj)
  leaf env sup nm goal region R γ Gs hn hg :=
    msAt_or (Ka.leaf env sup nm goal region R γ Gs hn hg) (Kg.leaf env sup nm goal region R γ Gs hn hg) hMs
  hop b laz th R γ Gs hb hj hf := keepI_or (Ka.hop b laz th R γ Gs hb.par hj hf) (Kg.hop b laz th R γ Gs hb hj hf)
  fork nex rc R γ Gs := by
    have h := Kg.fork nex rc R γ Gs
    cases Fk with
    | false => exact keepI_or (Ka.fork nex rc R γ Gs) h
    | true =>
      have key : ∀ (s0 s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map), A s0 →
          liftS (re : CM Map Nat) s0 = some (rc, s) → LL nex.laz s.g → liftS (forkL nex rc) s = some (x, s') →
          GXl s.g.re (sarR nex.laz) → A s' := fun s0 s x s' a e0 l e gx =>
        Ka.fork nex rc R γ Gs s x s' l e
          ((Ka.same ((nex.goal, R, γ) :: Gs)).neutral (P := fun _ => True) (ri := []) ncrh_re
            (fun g x g' _ e => (UpM.re').reBo g x g' e) s0 rc s trivial e0 a (gxd_of_gxl (l := [] ++ []) (by simp [GXl])))
          (gxd_of_gxl (by simpa using gx))
      cases Ms with
      | none =>
        intro s0 s x s' i e0 l e gx
        rcases i with a | i
        · exact Or.inl (key s0 s x s' a e0 l e gx)
        · exact Or.inr (h s0 s x s' i e0 l e gx)
      | some q =>
        intro D hT s0 s x s' i p l e gx
        by_cases a : A s0
        · exact Or.inl (key s0 s x s' a p.2.1 l e gx)
        · exact Or.inr (h D hT s0 s x s' (i.resolve_left a) ⟨hMs q rfl s0 a, p.2⟩ l e gx)
  forkSure laz th R γ Gs hth hn := keepI_or (Ka.forkSure laz th R γ Gs hth hn) (Kg.forkSure laz th R γ Gs hth hn)
  sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 i0 := by
    have ha : ∀ s x s', liftS (Comp.sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') → A s → A s' :=
      fun s x s' e a => Ka.sect laz s nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs trivial trivial a s x s'
        (fun h => h.elim) e a (gxd_of_gxl (by simp [GXl]))
    -- track CU1: the family at the branch starts is `A` there (then `A` at `+sect`, `hA'`) or `IG`'s
    have hp : ∀ s x s', (Hr → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk
          (some (SectBD Dl Rq (fun Gs s => A s ∨ IG Gs s) l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs))) →
        liftS (Comp.sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
        A s' ∨ (Hr → SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk
          (some (SectBD Dl Rq IG l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs))) := fun s x s' p e => by
      by_cases hr : Hr
      · obtain ⟨s3, s4, hb, k⟩ := (p hr).split
        obtain ⟨⟨γa, b3⟩, b4⟩ := hb.sectB
        rcases b3 with a3 | b3
        · exact Or.inl (ha s x s' e (hA' laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s (k _ (Or.inl a3))))
        rcases b4 with a4 | b4
        · exact Or.inl (ha s x s' e (hA' laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s (k _ (Or.inr a4))))
        exact Or.inr fun _ => k _ (hb.map ⟨⟨γa, b3⟩, b4⟩)
      · exact Or.inr fun h => (hr h).elim
    cases Sm
    · exact fun s x s' p e i gx => by
        rcases pdStart_or i0 with a0 | g0
        · exact Or.inl (ha s x s' e (hA laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s (fun h => (p h).drop) a0))
        · rcases i with a | g
          · exact Or.inl (ha s x s' e a)
          · rcases hp s x s' p e with a | p'
            · exact Or.inl a
            · exact Or.inr (Kg.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 g0 s x s' p' e g gx)
    · exact fun D hT => by
        rcases pdStart_or i0 with a0 | g0
        · exact dlSel_of fun s x s' p e _ _ =>
            Or.inl (ha s x s' e (hA laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s (fun h => (p h).drop) a0))
        · exact DlSel.imp (Kg.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs h1 h0 g0 D hT)
            fun k s x s' p e i gx => by
              rcases i with a | g
              · exact Or.inl (ha s x s' e a)
              · rcases hp s x s' p e with a | p'
                · exact Or.inl a
                · exact Or.inr (k s x s' p' e g gx)
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf hG hn hd0 hd s y s1 n s' e0 e _ i :=
    i.imp (Ka.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0.par hj0 hf0 hb.par hj hf (fun h => by cases h) hn hd0 hd s y s1 n s' e0 e trivial)
      (Kg.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf hG hn hd0 hd s y s1 n s' e0 e trivial)
  pastFork cod laz nom G R γ Gs := keepI_or (Ka.pastFork cod laz nom G R γ Gs) (Kg.pastFork cod laz nom G R γ Gs)
  rst {g _ γ _} s h := h.elim (fun a => (Kg.ckAny g _ γ).imp fun _ c => ⟨Or.inl a, c⟩)
    (fun i => (Kg.rst s i).imp fun _ h => ⟨Or.inr h.1, h.2⟩)
  ckAny := Kg.ckAny
  epil := HgOn.map Kg.epil fun h op laz th R γ Gs he hth =>
    keepI_or (Ka.hop ⟨[], [op], Termin.hop th⟩ laz th R γ Gs rfl (by nc_jmps) rfl) (h op laz th R γ Gs he hth)
  prol := HgOn.map Kg.prol fun h op t sur G R γ Gs ri he ht =>
    keepI_or (Ka.tail ⟨[], [hintPush op], Termin.hop t⟩ sur (fun _ => []) G R γ Gs ri rfl (by nc_jmps) nofun)
      (h op t sur G R γ Gs ri he ht)
  inc := PdOn.map Kg.inc fun h arg pro o G R γ Gs ri hb =>
    keepI_or (Ka.tail ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (fun _ => lazyReg arg) (fun _ => []) G R γ Gs ri hb.par
      (by nc_jmps) nofun) (h arg pro o G R γ Gs ri hb)
  sameS Gs :=
    { toKUStepsI := ⟨fun hc hr => keepI_or ((Ka.sameS Gs).neutral hc.ncr hr) ((Kg.sameS Gs).neutral hc hr), fun h => h.elim⟩,
      ask := fun h => h.elim,
      new := fun s o c h1 h2 i => i.imp ((Ka.sameS Gs).new s o c h1 h2) ((Kg.sameS Gs).new s o c h1 h2),
      move := fun h => h.elim,
      pot := (Kg.sameS Gs).pot }
  collapse nex R γ Gs := by
    cases Cs with
    | false => exact keepI_or (Ka.collapse nex R γ Gs) (Kg.collapse nex R γ Gs)
    | true => exact trivial
  -- track CU5 (CALC-COL): the composites; `A` goes through the collapse and the step after it one by one
  colForl := by
    cases Cs with
    | false => exact trivial
    | true =>
      cases Ms with
      | none =>
        intro r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 _ l0 g0 e0 fa g1 e
        rcases i0 with a | i
        · have a1 := Ka.collapse ⟨laz, th⟩ R γ Gs s0 _ s1 l0 e0 a (gxd_sub g0 fun y => by
            simp only [List.count_append]; omega)
          exact Or.inl (Ka.forl r o reg tst rs laz th R γ Gs ri hn (fun q y n => ⟨(ht q y n).1.par, (ht q y n).2⟩)
            s1 x s' ⟨fa, hr⟩ e a1 (gxd_sub g1 fun y => by simp only [List.nil_append, List.count_append]; omega))
        · exact Or.inr (Kg.colForl r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i trivial l0 g0 e0 fa g1 e)
      | some q =>
        -- track CU9: at a measure under the tie; `A` reads its own steps at `noD`, `IG`'s field gets the state fact
        intro D r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' i0 hg l0 g0 e0 fa g1 e
        by_cases a : A s0
        · have a1 := Ka.collapse ⟨laz, th⟩ R γ Gs s0 _ s1 l0 e0 a (gxd_sub (gxd_of_gxl (gxl_of_gxd g0)) fun y => by
            simp only [List.count_append]; omega)
          exact Or.inl (Ka.forl r o reg tst rs laz th R γ Gs ri hn (fun q y n => ⟨(ht q y n).1.par, (ht q y n).2⟩)
            s1 x s' ⟨fa, hr⟩ e a1 (gxd_sub (gxd_of_gxl (gxl_of_gxd g1)) fun y => by
              simp only [List.nil_append, List.count_append]; omega))
        · exact Or.inr (Kg.colForl D r o reg tst rs laz th R γ Gs ri hn ht hr s0 s1 x s' (i0.resolve_left a)
            ⟨hg.1, hMs q rfl s0 a⟩ l0 g0 e0 fa g1 e)
  colInc := by
    cases Cs with
    | false => exact trivial
    | true =>
      have ka : ∀ (pro o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
          (s0 s1 : GenSf Map) (x : Nat × Nat) (s' : GenSf Map),
          (∀ arg, (⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ : Blob).par = []) → A s0 → LL laz s0.g →
          GXD noD s0.g (softX Rq s0 ++ sarR laz) → collapseLazyAtomLS ⟨laz, th⟩ s0 = some (some (pro, o), s1) →
          incO (fun m => liftS m) pro o s1 = some (x, s') → A s' := by
        intro pro o laz th R γ Gs s0 s1 x s' hb a l0 g0 e0 e
        have a1 := Ka.collapse ⟨laz, th⟩ R γ Gs s0 _ s1 l0 e0 a g0
        unfold incO at e
        obtain ⟨arg, s2, e2, e⟩ := stateT_bind_some e
        obtain ⟨o', s3, e3, e⟩ := stateT_bind_some e
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have a2 := (Ka.same Gs).neutral (P := fun _ => True) ncrh_re (fun g x g' _ e => (UpM.re').reBo g x g' e) s1 arg s2
          trivial e2 a1 (gxd_of_gxl (show GXl _ [] from ⟨List.nodup_nil, fun _ h => nomatch h⟩))
        exact Ka.hop ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ laz (jmp0 o) R γ Gs (hb arg)
          (by nc_jmps) rfl s2 o' s3 trivial e3 a2 (gxd_of_gxl (show GXl _ [] from ⟨List.nodup_nil, fun _ h => nomatch h⟩))
      cases Ms with
      | none =>
        intro pro o laz th R γ Gs hn hb s0 s1 x s' i0 _ l0 g0 e0 fa g1 e
        rcases i0 with a | i
        · exact Or.inl (ka pro o laz th R γ Gs s0 s1 x s' (fun arg => (hb arg).par) a l0 g0 e0 e)
        · exact Or.inr (Kg.colInc pro o laz th R γ Gs hn hb s0 s1 x s' i trivial l0 g0 e0 fa g1 e)
      | some q =>
        intro D pro o laz th R γ Gs hn hb s0 s1 x s' i0 hg l0 g0 e0 fa g1 e
        by_cases a : A s0
        · exact Or.inl (ka pro o laz th R γ Gs s0 s1 x s' (fun arg => (hb arg).par) a l0 (gxd_of_gxl (gxl_of_gxd g0)) e0 e)
        · exact Or.inr (Kg.colInc D pro o laz th R γ Gs hn hb s0 s1 x s' (i0.resolve_left a) ⟨hg.1, hMs q rfl s0 a⟩
            l0 g0 e0 fa g1 e)
  lazyShut o laz l0 R γ Gs := msAt_or (Ka.lazyShut o laz l0 R γ Gs) (Kg.lazyShut o laz l0 R γ Gs) hMs
    (fun _ h => h.fst) fun s a h => h.ofT fun q hM ⟨s1, G1, γ1, b, i1, e1⟩ =>
      ⟨s1, G1, γ1, b, i1.resolve_left fun a1 => a (hEm q hM b s1 o s e1 a1), e1⟩
  kerf nex R γ Gs hj := msAt_or (Ka.kerf nex R γ Gs hj) (Kg.kerf nex R γ Gs hj) hMs
  softBond nex region R γ Gs hj := keepI_or
    (keepI_pre (Ka.softBond nex region R γ Gs hj) fun _ p => ⟨p.1, fun h => Bool.noConfusion h⟩)
    (Kg.softBond nex region R γ Gs hj)
  meanBond prol b subNed t aux region R γ Gs :=
    keepI_or (Ka.meanBond prol b subNed t aux region R γ Gs) (Kg.meanBond prol b subNed t aux region R γ Gs)
  mede th som laz R γ Gs hth := msAt_or (Ka.mede th som laz R γ Gs hth) (Kg.mede th som laz R γ Gs hth) hMs
  leap laz rest q r bys th R γ Gs s hl i :=
    i.imp (Ka.leap laz rest q r bys th R γ Gs s hl) (Kg.leap laz rest q r bys th R γ Gs s hl)
  drop laz th R γ Gs s hn i := i.imp (Ka.drop laz th R γ Gs s hn) (Kg.drop laz th R γ Gs s hn)
  brn := by
    cases Pd with
    | none => exact trivial
    | some f =>
      cases Nr with
      | false =>
        exact fun b rc G R γ Gs hb hj =>
          keepI_or (Ka.tail b _ (fun _ => []) G R γ Gs [rc] hb.par hj nofun) (Kg.brn b rc G R γ Gs hb hj)
      | true =>
        exact fun b rc y n R γ Gs hb hj =>
          keepI_or (Ka.tail b _ (fun _ => []) (CGoalL.pick y n) R γ Gs [rc] hb.par hj nofun)
            (Kg.brn b rc y n R γ Gs hb hj)
  prolBond := by
    cases Hg with
    | none => trivial
    | some f =>
      exact fun op t c sur region ri G R γ Gs he ht hf hs s x s' p e i gx => by
        by_cases ha : A s
        · exact Or.inl (hB _ c sur region s s' x e ha)
        · exact Or.inr (Kg.prolBond op t c sur region ri G R γ Gs he ht hf hs s x s'
            ⟨p.1, p.2.1, fun hr => hE hr c s (p.2.2 hr) ha⟩ e (i.resolve_left ha) gx)

/-- **The laws at `A ∨ IG`.**  Track C9x: at `IG`'s frame predicate `Fr`; `A`'s `enter` picks its ghost `w`.  Track C16:
at `IG`'s frame law `Fl`, `A`'s `enter` at a ghost `FlInh` gives. -/
theorem GFam.or {σ : Type} {IG : List (GEl S Γ) → σ → Prop} (A : σ → Prop) {Fr : Option (FrP Γ)}
    {Fl : Option (Γ → Γ → Prop)} [hI : FlInh Fr Fl] (Fg : GFam IG Fr Fl) : GFam (fun Gs s => A s ∨ IG Gs s) Fr Fl :=
  ⟨fun s hp h => h.imp id (Fg.perm s hp), fun s h => h.imp id (Fg.swap s), fun s h => h.imp id (Fg.shelve s),
    fun s hg h => h.imp id (Fg.dup0 s hg),
    fun {_ _ γ0 _} s h => h.elim (fun a => (hI.inh γ0).imp fun _ => FrAnd.imp (FlAnd.imp fun _ => Or.inl a)) fun i =>
      (Fg.enter s i).imp fun _ => FrAnd.imp (FlAnd.imp Or.inr),
    fun s h => ((FrAnd.imp FlAnd.or h).or).imp id (Fg.leave s),
    fun {_ _ γ _} s h => h.elim (fun a => ⟨γ, Or.inl a⟩) fun i => (Fg.reset s i).imp fun _ => Or.inr⟩

theorem liftS_ofGen {α : Type} (m : CM Map α) (g : Comp.Gen Map) : liftS m (GenSf.ofGen g) = (m g).map embS := rfl

/-- **A soft step's `KeepI` read on `CM`** at the empty soft map, through a simulation. -/
theorem keepI_ofSimS {α : Type} {I : GenSf Map → Prop} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CMS Map α}
    {n : CM Map α} {le : Bool} {D : Comp.Gen Map → Nat → Nat} {J : α → GenSf Map → Prop} {P' : GenSf Map → Prop}
    (h : KeepI GenSf.g I P' ri m D (fun _ => []) J) (hs : SimS m n le)
    (hp : ∀ g, P g → P' (GenSf.ofGen g) := by exact fun _ h => h) :
    KeepI id (fun g => I (GenSf.ofGen g)) P ri n D (fun _ => []) (fun x g => J x (GenSf.ofGen g)) :=
  fun g x g' p e i gx => h (GenSf.ofGen g) x (GenSf.ofGen g') (hp g p) (by
    cases le
    · rw [hs g, e]; rfl
    · exact hs g (x, g') e) i gx

theorem keepI_ofLiftS {α : Type} {I : GenSf Map → Prop} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    {D : Comp.Gen Map → Nat → Nat} {J : α → GenSf Map → Prop}
    (h : KeepI GenSf.g I (fun s => P s.g) ri (liftS m) D (fun _ => []) J) :
    KeepI id (fun g => I (GenSf.ofGen g)) P ri m D (fun _ => []) (fun x g => J x (GenSf.ofGen g)) :=
  keepI_ofSimS (le := false) h (simS_liftS m)

theorem forkSureO_sim (sur : Sure S) (o : Nat) :
    SimS (forkSureO (fun m => liftS m) sur o) (forkSureO (Map := Map) (fun m => m) sur o) false := by
  unfold forkSureO
  exact simS_bind (simS_liftS _) fun _ => simS_bind (simS_liftS _) fun _ => simS_bind (simS_liftS _) fun _ => simS_pure _

theorem forlTestO_sim (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) :
    SimS (forlTestO (fun m => liftS m) r o reg tst) (forlTestO (Map := Map) (fun m => m) r o reg tst) false := by
  unfold forlTestO
  refine simS_bind (simS_liftS _) fun _ => simS_bind ?_ fun _ => simS_bind (simS_liftS _) fun _ => simS_pure _
  cases reg
  · exact simS_liftS _
  · exact simS_pure _

/-- **The steps of `KUStepsG` read on `CM`** (the identity lift) at the empty soft map.  Track C16: at every switch, op
class, ghost law and per-block class of the bundle (`epil`, `prol`, `inc` read through likewise). -/
theorem KUStepsG.ofLiftS {Hh : Bool} {Ok : Option (Comp.Gen Map → Nat → List Pole → Prop)}
    {Rj : CGoalL S → GenSf Map → NextL S → GenSf Map → NextL S → GenSf Map → Prop} {Te : Prop}
    {Mg : Option (GenSf Map → Prop)} (Kg : KUStepsG S Map GenSf.g (fun m => liftS m) IG Ck Hh Pd Sm Op Hg Ac Nr Ok Ns (Fk := Fk) (Cs := Cs) (Rj := Rj) (Te := Te) (Dl := Dl) (Ms := Mg)) :
    KUStepsG S Map id (fun m => m) (fun Gs g => IG Gs (GenSf.ofGen g)) Ck Hh Pd Sm Op Hg Ac Nr Ok Ns (Fk := Fk) (Cs := Cs) (Dl := Dl)
      (Ms := Mg.map fun q g => q (GenSf.ofGen g)) where
  past cod nex nom region R γ Gs hj := keepI_ofLiftS (Kg.past cod nex nom region R γ Gs hj)
  copy first second R γ Gs hj := keepI_ofLiftS (Kg.copy first second R γ Gs hj)
  tail b sur rs G R γ Gs ri hb hj hd := keepI_ofLiftS (Kg.tail b sur rs G R γ Gs ri hb hj hd)
  same Gs := ⟨fun hc hr => keepI_ofLiftS ((Kg.same Gs).neutral hc hr), fun h => h.elim⟩
  forl r o reg tst rs laz th R γ Gs ri hth ht := by
    cases Cs with
    | false =>
      exact keepI_ofSimS (le := false) (P := fun g => ForlAt o th g ∧ ∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q ∈ ri)
        (Kg.forl r o reg tst rs laz th R γ Gs ri hth ht) (forlTestO_sim r o reg tst)
    | true => exact trivial
  split nex R γ Gs hj := keepI_ofLiftS (Kg.split nex R γ Gs hj)
  into nex axe R γ Gs hj := keepI_ofLiftS (Kg.into nex axe R γ Gs hj)
  simpleNext goal R γ Gs hg := keepI_ofLiftS (Kg.simpleNext goal R γ Gs hg)
  pastIf snd nex nom region R γ Gs hj := keepI_ofLiftS (Kg.pastIf snd nex nom region R γ Gs hj)
  lazyBound nex region R γ Gs hj := keepI_ofLiftS (Kg.lazyBound nex region R γ Gs hj)
  copyAll nex bys R γ Gs hj := keepI_ofLiftS (Kg.copyAll nex bys R γ Gs hj)
  leaf env sup nm goal region R γ Gs hn hg := by
    have h := Kg.leaf env sup nm goal region R γ Gs hn hg
    cases Mg with
    | none => exact keepI_ofLiftS h
    | some q => exact fun D hT => keepI_ofSimS (le := false) (h D hT) (simS_liftS _)
  hop b laz th R γ Gs hb hj hf := keepI_ofLiftS (P := fun g => OkSel Ok g b.body True) (Kg.hop b laz th R γ Gs hb hj hf)
  fork nex rc R γ Gs := by
    have h := Kg.fork nex rc R γ Gs
    cases Fk with
    | false => exact keepI_ofLiftS h
    | true =>
      cases Mg with
      | none =>
        exact fun s0 s x s' i e0 l e gx => h (GenSf.ofGen s0) (GenSf.ofGen s) x (GenSf.ofGen s') i
          (by rw [liftS_ofGen, e0]; rfl) l (by rw [liftS_ofGen, e]; rfl) gx
      | some q =>
        exact fun D hT s0 s x s' i p l e gx => h D hT (GenSf.ofGen s0) (GenSf.ofGen s) x (GenSf.ofGen s') i
          ⟨p.1, by rw [liftS_ofGen, p.2.1]; rfl, p.2.2⟩ l (by rw [liftS_ofGen, e]; rfl) gx
  forkSure laz th R γ Gs hth hn :=
    keepI_ofSimS (P := fun _ => True) (Kg.forkSure laz th R γ Gs hth hn) (forkSureO_sim laz.sure th.there)
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf hG hn hd0 hd g y g1 n g' e0 e _ i :=
    Kg.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf hG hn hd0 hd (GenSf.ofGen g) y (GenSf.ofGen g1) n
      (GenSf.ofGen g') (by rw [liftS_ofGen, e0]; rfl) (by rw [liftS_ofGen, e]; rfl) trivial i
  pastFork cod laz nom G R γ Gs := keepI_ofLiftS (P := fun _ => True) (Kg.pastFork cod laz nom G R γ Gs)
  rst s h := Kg.rst (GenSf.ofGen s) h
  ckAny := Kg.ckAny
  epil := HgOn.map Kg.epil fun h op laz th R γ Gs he hth =>
    keepI_ofLiftS (P := fun g => OkSel Ok g [op] True) (h op laz th R γ Gs he hth)
  prol := HgOn.map Kg.prol fun h op t sur G R γ Gs ri he ht => keepI_ofLiftS (h op t sur G R γ Gs ri he ht)
  inc := PdOn.map Kg.inc fun h arg pro o G R γ Gs ri hb => keepI_ofLiftS (h arg pro o G R γ Gs ri hb)

/-- **The laws read on `CM`** at the empty soft map.  Track C16: at every frame law `Fl`. -/
theorem GFam.ofGen {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl) :
    GFam (S := S) (fun Gs (g : Comp.Gen Map) => IG Gs (GenSf.ofGen g)) Fr Fl :=
  ⟨fun g hp h => Fg.perm _ hp h, fun g h => Fg.swap _ h, fun g h => Fg.shelve _ h, fun g hg h => Fg.dup0 _ hg h,
    fun g h => Fg.enter _ h, fun g h => Fg.leave _ h, fun g h => Fg.reset _ h⟩

end Or

/-- The soft steps at the constant invariant, over the goal stack (the count alone). -/
abbrev kgTrue (Γ : Type) : KUStepsGS (Γ := Γ) S Map (fun _ _ => True) :=
  KUStepsIS.toG (kuStepsIS_true (S := S) (Map := Map)) kuForkI_true

/-- The soft steps at "the soft map is not empty" (`kuStepsIS_ne`), over the goal stack. -/
abbrev kgNE (Γ : Type) : KUStepsGS (Γ := Γ) S Map (fun _ => SoftNE (Map := Map)) :=
  KUStepsIS.toG kuStepsIS_ne kuForkI_ne

/-- **Back from `SoftNE ∨ _` at the empty soft map** (no state `GenSf.ofGen g` has a non-empty soft map). -/
theorem kur_ofOr {α : Type} {I : Comp.Gen Map → Prop} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} {J : α → Comp.Gen Map → Prop}
    (h : kurT id (fun g => SoftNE (GenSf.ofGen g) ∨ I g) P ri m Q ro D (fun _ => [])
      (fun x g => SoftNE (GenSf.ofGen g) ∨ J x g)) : kurT id I P ri m Q ro D (fun _ => []) J :=
  kur_postI (kur_preI h fun _ _ i => Or.inr i) fun _ _ _ h => h.resolve_left fun h => h rfl

section Steps
variable {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
  {Hr : Prop} {Rk : SixRunK S Map} {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
  {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool}
  {Dl : Option (Comp.Gen Map → Nat → Nat)} {Fk : Bool} {Cs : Bool}

/-- **The soft steps the unary run reads** (track CU8; was written out at each use): `SoftNE ∨ IG` from a bundle
whose state fact holds at the empty soft map (`MsU`), at the trivial fact. -/
theorem KUStepsGS.orNE {Ms : Option (GenSf Map → Prop)} [MsU Ms]
    (Kg : KUStepsGS S Map IG (fun _ => []) Ck True runKH false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms)) :
    KUStepsGS S Map (fun Gs s => SoftNE s ∨ IG Gs s) (fun _ => []) Ck True runKH false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns)
      (Fk := Fk) (Cs := Cs) (Ms := msT Ms) :=
  (kgNE Γ).or Kg softNE_sixHistH softNE_ofBranch (hgOn_of fun _ _ _ _ _ _ _ e h => softNE_tailBondS e h)
    (hgOn_of fun _ _ _ h hn => epilHist_orNE h hn) (fun q e s h => MsU.emp q e s h)
    fun _ _ _ _ _ _ e h => softNE_liftS e h

/-- **`+kerf` at every measure, its register out** (`KUStepsGS.kerfK` through `kerfS_sim`; track U3: at a
stack family, read at the empty soft map). -/
theorem kur_kerfReg (Kg : KUStepsGS S Map IG (fun _ => []) Ck Hr Rk false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {P : Comp.Gen Map → Prop} (nex : NextL S) (hj : NoA nex.th) (hP : ∀ g, P g → LL nex.laz g) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial)
    (hq : ∀ q, Ms = some q → ∀ s : GenSf Map, ¬ SoftNE s → q s := by exact fun q e s h => MsU.emp q e s h) :
    kurT id (fun g => IG ((nex.goal, R, γ) :: Gs) (GenSf.ofGen g)) P (sarR nex.laz) (kerf nex : CM Map (Nat × Nat))
      (fun _ _ => True) (fun x => [x.2]) D (fun _ => [])
      (fun x g => IG ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) (GenSf.ofGen g)) :=
  kur_ofSimS (Kg.kerfK Dx (P := fun s => ¬ SoftNE s ∧ P s.g) nex hj R γ Gs (fun _ h => hP _ h.2) hT
    fun q e s h => hq q e s h.1) (kerfS_sim (le := false) nex) fun _ h => ⟨fun h' => h' rfl, h⟩

/-- **`+collapse-lazy-atom` at every measure, with the label `+forl` joins at** (`KUStepsGS.collapseK`
through `collapseLazyAtomLS_lifts`; track U3: at a stack family).  Track CU5 (CALC-COL): to the invariant `ColJ` read
on `CM` (at `Cs = true` the start that rides is the `CM` state itself). -/
theorem kur_collapseForl (Kg : KUStepsGS S Map IG (fun _ => []) Ck Hr Rk false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat}
    (Dx : DAx (Map := Map) D) (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (E : List Nat) :
    kurT id (fun g => IG ((nex.goal, R, γ) :: Gs) (GenSf.ofGen g)) (fun g => LL nex.laz g) (sarR nex.laz ++ E)
      (collapseLazyAtomL nex : CM Map (Option (Nat × Nat)))
      (fun x g => (∀ p, x = some p → ForlAt p.2 nex.th g) ∧ (x = Option.none → sarR nex.laz = []))
      (fun x => (x.elim [] fun p => [p.1]) ++ E) D (fun _ => [])
      (ColJ Cs id (fun _ => []) D (fun Gs g => IG Gs (GenSf.ofGen g)) (collapseLazyAtomL (Map := Map)) Ac nex R γ Gs E) := by
  intro g x g' p e
  have es : collapseLazyAtomLS nex (GenSf.ofGen g) = some (x, GenSf.ofGen g') :=
    (collapseLazyAtomLS_lifts HoonMap.empty nex
      (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g).trans (by rw [e]; rfl)
  obtain ⟨l, b, c, q, i⟩ := Kg.collapseK Dx nex R γ Gs E (GenSf.ofGen g) x (GenSf.ofGen g') p es
  refine ⟨l, b, c, q, fun i0 gx => ?_⟩
  cases Cs with
  | false => exact i i0 gx
  | true =>
    cases x with
    | none => exact i i0 gx
    | some q => exact ⟨g, i0, p, gx, e⟩

theorem incO_sim (pro o : Nat) :
    SimS (incO (fun m => liftS m) pro o) (incO (Map := Map) (fun m => m) pro o) false := by
  unfold incO
  exact simS_bind (simS_liftS _) fun _ => simS_bind (simS_liftS _) fun _ => simS_pure _

/-- **The composite fields read on `CM`** (track CU5, CALC-COL), at every measure. -/
theorem kur_colForlU (Kg : KUStepsGS S Map IG (fun _ => []) Ck Hr Rk false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms))
    [MsU Ms] (D : Comp.Gen Map → Nat → Nat) :
    SmSel Cs True (ColForlAt id (fun m => m) (fun Gs g => IG Gs (GenSf.ofGen g)) (collapseLazyAtomL (Map := Map)) true Op D
      (fun _ => []) fun R Gs _ => TieD Dl Sm R Gs D) := by
  cases Cs with
  | false => exact trivial
  | true =>
    have e0' : ∀ {laz : Lazy S} {th : Jmp} {g0 g1 : Comp.Gen Map} {a : Option (Nat × Nat)},
        collapseLazyAtomL ⟨laz, th⟩ g0 = some (a, g1) →
        collapseLazyAtomLS ⟨laz, th⟩ (GenSf.ofGen g0) = some (a, GenSf.ofGen g1) := fun {laz th g0 _ _} e0 =>
      (collapseLazyAtomLS_lifts HoonMap.empty ⟨laz, th⟩
        (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g0).trans (by rw [e0]; rfl)
    cases Ms with
    | none =>
      intro r o reg tst rs laz th R γ Gs ri hn ht hr g0 g1 x g' i0 _ l0 x0 e0 fa x1 e
      exact Kg.colForl r o reg tst rs laz th R γ Gs ri hn ht hr (GenSf.ofGen g0) (GenSf.ofGen g1) x (GenSf.ofGen g') i0
        trivial l0 (gxd_of_gxl (gxl_of_gxd x0)) (e0' e0) fa (gxd_of_gxl (gxl_of_gxd x1))
        ((forlTestO_sim r o reg tst g1).trans (by rw [e]; rfl))
    | some q =>
      -- track CU9: at the measure itself, under the tie; the state fact holds at the empty soft map
      intro r o reg tst rs laz th R γ Gs ri hn ht hr g0 g1 x g' i0 hT l0 x0 e0 fa x1 e
      exact Kg.colForl D r o reg tst rs laz th R γ Gs ri hn ht hr (GenSf.ofGen g0) (GenSf.ofGen g1) x (GenSf.ofGen g') i0
        ⟨hT, MsU.emp q rfl (GenSf.ofGen g0) fun hn => hn rfl⟩ l0 x0 (e0' e0) fa x1
        ((forlTestO_sim r o reg tst g1).trans (by rw [e]; rfl))

theorem kur_colIncU (Kg : KUStepsGS S Map IG (fun _ => []) Ck Hr Rk false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms))
    [MsU Ms] (D : Comp.Gen Map → Nat → Nat) :
    SmSel Cs True (ColIncAt id (fun m => m) (fun Gs g => IG Gs (GenSf.ofGen g)) (collapseLazyAtomL (Map := Map)) true Op D
      (fun _ => []) fun R Gs _ => TieD Dl Sm R Gs D) := by
  cases Cs with
  | false => exact trivial
  | true =>
    have e0' : ∀ {laz : Lazy S} {th : Jmp} {g0 g1 : Comp.Gen Map} {a : Option (Nat × Nat)},
        collapseLazyAtomL ⟨laz, th⟩ g0 = some (a, g1) →
        collapseLazyAtomLS ⟨laz, th⟩ (GenSf.ofGen g0) = some (a, GenSf.ofGen g1) := fun {laz th g0 _ _} e0 =>
      (collapseLazyAtomLS_lifts HoonMap.empty ⟨laz, th⟩
        (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g0).trans (by rw [e0]; rfl)
    cases Ms with
    | none =>
      intro pro o laz th R γ Gs hn hb g0 g1 x g' i0 _ l0 x0 e0 fa x1 e
      exact Kg.colInc pro o laz th R γ Gs hn hb (GenSf.ofGen g0) (GenSf.ofGen g1) x (GenSf.ofGen g') i0 trivial l0
        (gxd_of_gxl (gxl_of_gxd x0)) (e0' e0) fa (gxd_of_gxl (gxl_of_gxd x1)) ((incO_sim pro o g1).trans (by rw [e]; rfl))
    | some q =>
      intro pro o laz th R γ Gs hn hb g0 g1 x g' i0 hT l0 x0 e0 fa x1 e
      exact Kg.colInc D pro o laz th R γ Gs hn hb (GenSf.ofGen g0) (GenSf.ofGen g1) x (GenSf.ofGen g') i0
        ⟨hT, MsU.emp q rfl (GenSf.ofGen g0) fun hn => hn rfl⟩ l0 x0 (e0' e0) fa x1
        ((incO_sim pro o g1).trans (by rw [e]; rfl))

#check @incO_sim
#check @kur_colForlU
#check @kur_colIncU

/-- `finS` simulates `finM` (the `%6` tail for `%pick`). -/
theorem finS_sim {le : Bool} (nexCond : NextL S) (lazy : Lazy S) :
    SimS (finS (Map := Map) nexCond lazy) (finM nexCond lazy) le := by
  unfold finS finM
  exact simS_withSoft (simS_ite _ (simS_liftS _) (simS_bind (simS_liftS _) fun o =>
    simS_bind (lazyShutS_sim _ _) fun _ => simS_liftS _))

/-- **The `%6` tail `finM` at every measure** (`kurs_finS` through `finS_sim`; track U3: at a stack
family).  Track CU8: at `SoftNE ∨ IG` (`KUStepsGS.orNE`), so that `+lazy-shut`'s field in `MsAt`'s form is read
where the soft map is empty; under the stack tie. -/
theorem kur_finM [OpBase true Op] [MsU Ms] (Kg : KUStepsGS S Map IG (fun _ => []) Ck True runKH false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs) (Ms := Ms)) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    (St : KUSteps S Map D) (nexCond : NextL S) (lazy : Lazy S) (hj : NoA nexCond.th) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial) :
    kurT id (fun g => IG ((nexCond.goal, lazy :: R, γ) :: Gs) (GenSf.ofGen g)) (fun g => LL nexCond.laz g ∧ LL lazy g)
      (sarR nexCond.laz ++ sarR lazy) (finM nexCond lazy : CM Map (NextL S)) (fun x g => LG x.goal g) (fun x => sarR x.laz) D
      (fun _ => []) (fun x g => IG ((x.goal, R, γ) :: Gs) (GenSf.ofGen g)) :=
  kur_ofOr (kur_ofSimS (kurs_finS Dx St Kg.orNE nexCond lazy hj R γ Gs hT) (finS_sim (le := false) nexCond lazy))

end Steps

/-! ## The direct call with `mono` `&` -/

/-- **`+mono-try-call`'s loop at every measure**: every register of the need is defined once (`%mov`
from the register taken apart), and so are the two fresh registers of each split (`%hed`, `%tal`). -/
theorem kur_monoTryLoopD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (fail : Nat) :
    ∀ (ned : Need) (r o : Nat), kurT (Map := Map) id (fun _ => True) (fun _ => True) (flattenNeed ned)
      (monoTryLoop fail ned r o) (fun _ _ => True) (fun _ => []) D
  | Need.none, r, o => by
    unfold monoTryLoop; exact kur_pure (fun _ _ => trivial) fun y => by simp
  | Need.this rn, r, o => by
    unfold monoTryLoop
    exact kur_ite _ (fun _ _ _ _ e => by simp [crashM] at e)
      (Dx.emit _ _ [] fun y => by simp [blockDefs, aliasDst, flattenNeed])
  | Need.pair h t, r, o => by
    unfold monoTryLoop
    refine kur_bind (Dx.re' _) fun rt => kur_bind (Dx.re' _) fun rh => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail t rt o) (flattenNeed h ++ [rt, rh])
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [flattenNeed, List.count_append, List.count_cons, List.count_nil]; omega)
      (fun _ _ => Nat.le_refl _)) fun ot => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail h rh ot) [rt, rh]
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [List.count_append, List.nil_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun oh => ?_
    refine kur_bind (Dx.emit _ ([] ++ [rt, rh]) [] fun y => by
      simp only [blockDefs, aliasDst, List.filterMap_cons, List.filterMap_nil, List.nil_append, List.count_cons,
        List.count_nil]; split <;> split <;> omega) fun os => ?_
    exact Dx.emit0 _ rfl []
  | Need.both rn h t, r, o => by
    unfold monoTryLoop
    refine kur_bind (Dx.re' _) fun rt => kur_bind (Dx.re' _) fun rh => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail t rt o) (flattenNeed h ++ [rt, rh, rn])
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [flattenNeed, List.count_append, List.count_cons, List.count_nil]; omega)
      (fun _ _ => Nat.le_refl _)) fun ot => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx fail h rh ot) [rt, rh, rn]
      (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun y => by simp only [List.count_append, List.nil_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun oh => ?_
    refine kur_ite _ (fun _ _ _ _ e => by simp [crashM] at e) ?_
    refine kur_bind (Dx.emit _ ([] ++ [rt, rh, rn]) [] fun y => by
      simp only [blockDefs, aliasDst, List.filterMap_cons, List.filterMap_nil, List.nil_append, List.count_cons,
        List.count_nil]; split <;> split <;> split <;> omega) fun os => ?_
    exact Dx.emit0 _ rfl []

/-- **The call blocks of `mono` `&` at every measure**: the goal's tree is consumed by `+kerf`, whose
register the merge block defines (`%mov`), the need's registers by `+mono-try-call`; the fresh register
`sub-pes` is out. -/
theorem kur_monoBlocksD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (b : Bell) (key : Option Noun)
    (subNed : Need) (goal : CGoalL S) (hgj : GoalJ NoA goal) :
    kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal ++ flattenNeed subNed) (monoBlocks b key subNed goal)
      (fun _ _ => True) (fun x => [x.1]) D := by
  have triv : ∀ g g' : Comp.Gen Map, g.bo ≤ g'.bo → True → True := fun _ _ _ _ => trivial
  unfold monoBlocks
  rcases key with _ | k <;> cases goal
  rotate_left
  · refine kur_bind (Dx.re' _) fun subPes => ?_
    refine kur_bind (Dx.emit0 _ rfl _) fun opt => ?_
    refine kur_bind (Dx.emit0 _ rfl _) fun pes => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx pes subNed subPes opt) [subPes] (F := fun _ => True) triv)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp [sarG, List.count_append])
      (fun _ _ => Nat.le_refl _)) fun o => ?_
    exact kur_pure (fun _ _ => trivial) fun y => by simp
  all_goals
    refine kur_bind (kur_conseq (kur_frame (kur_postE (kur_simpleNextL Dx _) fun _ _ _ _ e =>
      simpleNextL_ends (goalJ_noA_iff.mp hgj) _ _ _ e) (flattenNeed subNed) (F := fun _ => True) triv)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun nex => ?_
    refine kur_preA fun hn => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_kerfReg (kgTrue Unit) Dx (P := fun g => LG nex.goal g) nex hn (fun _ h => h)
      [] () []) (flattenNeed subNed)
      (F := fun _ => True) triv) (fun _ h => ⟨h, trivial⟩) (fun _ _ _ => trivial) (fun _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun a => ?_
    rcases a with ⟨out, pro⟩
    refine kur_bind (Dx.re' _) fun merged => kur_bind (Dx.re' _) fun subPes => ?_
    refine kur_bind (Dx.emit _ _ (flattenNeed subNed ++ [subPes]) fun y => by
      simp only [blockDefs, aliasDst, List.filterMap_cons, List.filterMap_nil, List.count_append, List.count_cons,
        List.count_nil, List.cons_append, List.nil_append]; omega) fun merge => ?_
    refine kur_bind (Dx.re' _) fun proOpt => kur_bind (Dx.re' _) fun proPes => ?_
    refine kur_bind (Dx.emit _ _ (flattenNeed subNed ++ [subPes] ++ [proPes]) fun y => by
      simp only [blockDefs, aliasDst_callOp, List.filterMap_cons, List.filterMap_nil, List.count_append,
        List.count_cons, List.count_nil, List.nil_append]; omega) fun opt => ?_
    refine kur_bind (Dx.emit _ _ (flattenNeed subNed ++ [subPes]) fun y => by
      simp only [blockDefs, aliasDst_callOp, List.filterMap_cons, List.filterMap_nil, List.count_append,
        List.count_cons, List.count_nil, List.nil_append]; omega) fun pes => ?_
    refine kur_bind (kur_conseq (kur_frame (kur_monoTryLoopD Dx pes subNed subPes opt) [subPes] (F := fun _ => True) triv)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _)) fun o => ?_
    exact kur_pure (fun _ _ => trivial) fun y => by simp

/-- **A fact asked at the run's measure above a floor** (track CU7, CALC-MEAS for `MonoKeep`): at the default `none`
at `noD` (the old statement: the step's own registers distinct and below `re`); at a floor `some f` at every measure
`D` above `f`, where the family sees the floor's count (at `keyDK`: no key of `cond` and no definition at or above
`re`; the step's registers defined in no block and no keys). -/
@[reducible] def MlKeep : Option (Comp.Gen Map → Nat → Nat) → ((Comp.Gen Map → Nat → Nat) → Prop) → Prop
  | none, K => K noD
  | some f, K => ∀ D : Comp.Gen Map → Nat → Nat, (∀ g y, f g y ≤ D g y) → K D

/-- **The call blocks of `mono` `&` keep a stack family** (track U3): the one step of the whole-subject
run with no soft counterpart (the merge block has the parameter `merged`, the hops into it pass
`pro-opt`, `pro-pes`).  From the goal on top and the callee's need on registers below `re`, the argument's
tree `lazyReg sub-pes` at the block `+mono-try-call` returns is on top.  At `DI`: OPEN, EXECUTED
(`checks/Ska/UnaryEndCheck.lean`, `gateM`: the twin of `DI` at the top tree before and after).  Track CU7: at a floor
`Ml = some f` asked at every measure above `f` (`MlKeep`; the default `none` is the old statement), `MonoKeep.at`. -/
def MonoKeep {Γ : Type} (IG : List (GEl S Γ) → Comp.Gen Map → Prop)
    (Ml : Option (Comp.Gen Map → Nat → Nat) := none) : Prop :=
  ∀ (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
    GoalJ NoA goal →
    MlKeep Ml fun D => KeepI id (IG ((goal, R, γ) :: Gs)) (fun g => LG goal g ∧ ∀ q ∈ flattenNeed subNed, q < g.re)
      (sarG goal ++ flattenNeed subNed) (monoBlocks b key subNed goal) D (fun _ => [])
      (fun x => IG ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs))

/-- **`MonoKeep` at the measure of the run** (track CU7): the old statement (`noD`) at the default, the field at a
floor `f` at every measure above it. -/
theorem MonoKeep.at {Γ : Type} {IG : List (GEl S Γ) → Comp.Gen Map → Prop} {Ml : Option (Comp.Gen Map → Nat → Nat)}
    (Mk : MonoKeep IG Ml) (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hgj : GoalJ NoA goal) {D : Comp.Gen Map → Nat → Nat}
    (hMl : ∀ f, Ml = some f → ∀ g y, f g y ≤ D g y) :
    KeepI id (IG ((goal, R, γ) :: Gs)) (fun g => LG goal g ∧ ∀ q ∈ flattenNeed subNed, q < g.re)
      (sarG goal ++ flattenNeed subNed) (monoBlocks b key subNed goal) D (fun _ => [])
      (fun x => IG ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs)) := by
  cases Ml with
  | none => exact keepI_ofNoD (Mk b key subNed goal R γ Gs hgj)
  | some f => exact Mk b key subNed goal R γ Gs hgj D (hMl f rfl)

theorem monoKeep_true {Γ : Type} : MonoKeep (S := S) (Map := Map) (Γ := Γ) (fun _ _ => True) :=
  fun _ _ _ _ _ _ _ _ => keepI_true

/-- **The direct call of `mono` `&` past `b-ned` at every measure** (`callPathDM`): the need on fresh
registers, the call blocks (`kur_monoBlocksD`; track U3: `MonoKeep` for the family), the formula's run or
its skip, `+past`, the subject's run toward `sub-pes`, `+copy`; track U3: over the goal stack of a family
`IG` (the argument's tree rides on the formula's run, `shelve`, as in `kurs_callArg`). -/
theorem kur_callPathDM {Γ : Type} {IG : List (GEl S Γ) → Comp.Gen Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Fr : Option (FrP Γ)} {Fl : Option (Γ → Γ → Prop)} (Fg : GFam IG Fr Fl) {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Fk : Bool} {Cs : Bool}
    {Mg : Option (Comp.Gen Map → Prop)} (Kg : KUStepsG S Map id (fun m => m) IG Ck true Pd Sm Op Hg Ac Nr (Ns := Ns) (Fk := Fk) (Cs := Cs) (Dl := Dl) (Ms := Mg))
    {Ml : Option (Comp.Gen Map → Nat → Nat)} (Mk : MonoKeep IG Ml) {D : Comp.Gen Map → Nat → Nat}
    (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (env : CallEnv)
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (p q : Nomm) (b : Bell) (key : Option Noun) (bNed : NeedOrd)
    (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) id IG R γ Gs rp (addD D F) NoA))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) id IG R γ Gs rq (addD D F) NoA))
    (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (goal : CGoalL S) (hgj : GoalJ NoA goal) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs D := by exact trivial)
    (hMl : ∀ f, Ml = some f → ∀ g y, f g y ≤ D g y := by exact fun _ e => nomatch e) :
    kurT (Map := Map) id (IG ((goal, R, γ) :: Gs)) (LG goal) (sarG goal) (callPathDM env rp rq p q b key bNed goal region)
      (fun nex g => LG nex.goal g) (fun nex => sarR nex.laz) D (fun _ => []) (fun x => IG ((x.goal, R, γ) :: Gs)) := by
  unfold callPathDM
  refine kur_bind (kur_conseq (Q' := fun x g => LG goal g ∧ ∀ q ∈ flattenNeed x, q < g.re)
    (kur_frame ((Kg.same _).lift kuLift_id (ncrh_needOrdAllocRegs bNed)
    (kur_post (P := fun _ => True) (kus_needOrdAllocRegs Dx bNed) fun _ _ _ _ e _ => needOrdAllocRegs_lt bNed e)) (sarG goal)
    (F := LG goal) (fun g g' k h => kum_lg_up h k)) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => ⟨h.2, h.1⟩)
    (fun y => by simp) (fun _ _ => Nat.le_refl _)) fun subNed => ?_
  refine kur_bind (kur_conseq (kur_addI (kur_conseq (kur_monoBlocksD Dx b key subNed goal hgj) (fun _ h => h.1)
    (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) (Mk.at b key subNed goal R γ Gs hgj hMl))
    (fun _ h => h) (fun _ _ h => h) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun a => ?_
  rcases a with ⟨subPes, callBlock⟩
  exact kur_conseq (kur_preI (kum_bin (R := R) kuLift_id St Fg Kg.toKUBinI noA_jmp0 env.cod p (fun F R' => hp F R' γ Gs) hpa
    (ofSure (lazyReg subPes)) (kum_fol (KRT.app (hq (sarR (ofSure (lazyReg subPes))) (ofSure (lazyReg subPes) :: R) γ Gs)
      (hT.le fun g y => by tie_arith)) hqa q (jmp0 callBlock) (noA_jmp0 _) region)
    region hT) fun g _ i => Fg.shelve g i)
    (fun g _ => ⟨trivial, ll_ofSure _ _⟩) (fun _ _ h => h) (fun y => by rw [kur_sarR_reg]; simp)
    (fun _ _ => Nat.le_refl _)

#check @kgTrue
#check @kur_kerfReg
#check @kur_collapseForl
#check @finS_sim
#check @kur_finM
#check @kur_monoTryLoopD
#check @kur_monoBlocksD
#check @kur_callPathDM
#check @SoftNE
#check @kuStepsIS_ne
#check @kuForkI_ne
#check @keepI_or
#check @runKH
#check @noRing
#check @noRing_eq
#check @runKH_eq
#check @soft_sixHistH
#check @softNE_sixHistH
#check @KUStepsGS.toHr
#check @KUStepsGS.or
#check @msAt_or
#check @MsU
#check @MsU.map
#check @KUStepsGS.orNE
#check @GFam.or
#check @keepI_ofSimS
#check @KUStepsG.ofLiftS
#check @GFam.ofGen
#check @kgNE
#check @kur_ofOr
#check @HgOn.map
#check @hgOn_of
#check @PdOn.map
#check @softNE_tailBondS
#check @epilHist_orNE
#check @FlInh
#check @flInh_none
#check @flInh_refl
#check @FlAnd.or
#print axioms KUStepsGS.or
#print axioms GFam.or
#print axioms KUStepsG.ofLiftS
#print axioms softNE_tailBondS
#print axioms epilHist_orNE
#check @MonoKeep
#check @MlKeep
#check @MonoKeep.at
#check @monoKeep_true
#check @forlTestO_sim
#check @softNE_ofBranch

end Raw
end SkaModel
end Formalization
