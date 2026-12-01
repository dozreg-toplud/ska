import lemmas.Compiler.RegisterFastHalts
import lemmas.Compiler.PokeLinkAnaRegs

/-!
# What `+register-fast` returns: `RegFastKeep RegsOK` (track P, README Gaps 23)

Track F's `RegisterFastHalts.lean` runs the gate forward and proves that it RETURNS on tidy
socks (`regFastRet`).  The analysis needs more of its returns, on every pair of socks
(`FastKeep`, `Ska/RegsKeep.lean`): the registrations stay `RegsOK`, and that asks the keys of
`core` to be paths.  The key `+register-template` writes is the path the gate passes:
`~[label]` at a root registration (line 1162), `[label i.past]` at a child (line 1199), with
`label` an atom and `i.past` an element of `root` or `batt` (lines 1178 to 1192).  Track F's
abstract run (`registerFast_out`) sees a cell there and no more.

So here the same forward run of F's cut, as partial correctness: a return of the gate is
`[miss reg]`, or `[miss out]` with `out` a return of `+register-template` on `reg` at a path
that is a `lest` of atoms (`RfPost`).  Where the run may crash (`huge:so`, the `?>` of
`+register-template`) the proof splits on the sub-run and the crash leaves nothing to show.

* `rfL2_post` (`sock-loop`), `rfL1_post` (`past-loop`), `rfRoot_post`, `rfChild_post`;
* **`regFast_post`**: the gate;
* **`regFast_keeps_ok : RegFastKeep RegsOK`**; **`anaRegsGood_pill`**: `AnaRegsGood env` for
  every `env` whose `registerFast` is the pill's decoded run.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel

/-- What a return of `+register-fast` on the registrations `reg` is: `[miss reg]`, or
`[miss out]` with `out` a return of `+register-template` on `reg` at a path that is a `lest`
of atoms. -/
def RfPost (reg x : Noun) : Prop :=
  ∃ m r', x = C m r' ∧
    (r' = reg ∨ ∃ pax tem clue, LestOf AtomN pax ∧ registerTemplateP pax tem clue reg = some r')

theorem rfPost_same (reg m : Noun) : RfPost reg (C m reg) := ⟨m, reg, rfl, Or.inl rfl⟩

set_option maxHeartbeats 4000000 in
/-- **What `sock-loop` returns** (induction on `socks`, tidy sock cells): what the outer loop
returns on `t.past` (`hk`), or `+register-template` at the path `[label i.past]`. -/
theorem rfL2_post (lab : Nat) (y1 y2 l1 pt pastT cb b1 b2 par data miss root co bt ar nw bat sam df : Noun)
    (cf : Cape) (a : Nat) (ha : 1 < a) (h3 : Hoon.capF a = 3) (hpy : LestOf AtomN (C y1 y2))
    (hk : ∀ x, nock (C l1 (C pastT (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C (A lab) (C data
      (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) l1 = some x →
      RfPost (C root (C co (C bt (C ar nw)))) x) :
    ∀ socks : List Noun, (∀ s ∈ socks, TidyCell s) →
      ∀ x, nock (rfT2 rfL2 (listN socks) (C (A lab) (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df) (C cb (C b1 b2))
        (A a) par (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat sam) rfL2 = some x →
        RfPost (C root (C co (C bt (C ar nw)))) x := by
  have hrt := ana_rtArm
  simp only [armtab.«s8/register-template».cax] at hrt
  intro socks
  induction socks with
  | nil =>
    intro _ x hX
    have hp : nock (rfT2 rfL2 (A 0) (C (A lab) (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df) (C cb (C b1 b2))
        (A a) par (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat sam) rfPrMissPath =
        nock (C l1 (C pastT (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C (A lab) (C data
          (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) l1 := by
      rw [rfPrMissPath_eq, rf_print _ _ _ _ _ (by rf_ps)]
      simp [nock_exec, rfT2]
    rw [congrArg (nock (C rfL2 _)) rfL2_eq] at hX
    simp [nock_exec, eqCode, hp] at hX
    exact hk x hX
  | cons s st ih =>
    intro hs x hX
    obtain ⟨sc, sd, rfl, hsd⟩ := hs s List.mem_cons_self
    have ih' := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hH := rfHuge_run rfL2 (listN st) (C (A lab) (C y1 y2)) l1 (C pt pastT) (C cb (C b1 b2)) (A a) par (A lab)
      data (C miss (C root (C co (C bt (C ar nw))))) bat sam (Sock.mk sc sd) (Sock.mk cf df)
    simp only [sock_toNoun_mk] at hH
    rw [congrArg (nock (C rfL2 _)) rfL2_eq] at hX
    cases hb : So.huge (Sock.mk sc sd) (Sock.mk cf df) with
    | none =>
      rw [hb] at hH
      simp [nock_exec, eqCode, hH] at hX
    | some b =>
      rw [hb] at hH
      simp only [Option.map_some] at hH
      cases b with
      | false =>
        simp [nock_exec, eqCode, hH, loob] at hX
        exact ih' x hX
      | true =>
        obtain ⟨r, d2, hd⟩ := darn_child (C b1 b2) sd sc a ha h3
        have hD := rfDarn_run rfL2 (listN st) (C (A lab) (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df) cb (C b1 b2)
          par (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat sam a (Sock.mk sc sd)
        rw [hd] at hD
        simp only [Option.map_some, sock_toNoun_mk, Cape.toNoun] at hD
        have hM : nock (C (C (C (A 0) r.toNoun) (C (C b1 b2) d2))
            (rfT2 rfL2 (C (C sc.toNoun sd) (listN st)) (C (A lab) (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df)
              (C cb (C b1 b2)) (A a) par (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat sam))
            rfPrMatched = (nock (C rtBat (C (C (C (A lab) (C y1 y2)) (C (C (C (A 0) r.toNoun) (C (C b1 b2) d2))
              (C data (C root (C co (C bt (C ar nw))))))) ana)) rtBat).map fun out => C miss out := by
          rw [rfPrMatched_eq, rf_print _ _ _ _ _ (by rf_ps)]
          cases ho : nock (C rtBat (C (C (C (A lab) (C y1 y2)) (C (C (C (A 0) r.toNoun) (C (C b1 b2) d2))
              (C data (C root (C co (C bt (C ar nw))))))) ana)) rtBat <;>
            simp [nock_exec, rfT2, rfRtChild, hrt, rtArm_eq, ho]
        cases ho : nock (C rtBat (C (C (C (A lab) (C y1 y2)) (C (C (C (A 0) r.toNoun) (C (C b1 b2) d2))
            (C data (C root (C co (C bt (C ar nw))))))) ana)) rtBat with
        | none =>
          rw [ho] at hM
          simp [nock_exec, eqCode, hH, loob, hD, hM] at hX
        | some out =>
          rw [ho] at hM
          simp [nock_exec, eqCode, hH, loob, hD, hM] at hX
          subst hX
          exact ⟨miss, out, rfl, Or.inr ⟨C (A lab) (C y1 y2), _, data, ⟨trivial, hpy.listOf⟩,
            by rw [registerTemplateP_bat]; exact ho⟩⟩

set_option maxHeartbeats 4000000 in
/-- **What `past-loop` returns** (induction on `past`, `lest`s of atoms): `gen(miss &)`, or what
`sock-loop` returns on the socks of `core` at `i.past`. -/
theorem rfL1_post (lab : Nat) (cb b1 b2 par data miss root co bt ar nw bat sam df : Noun)
    (cf : Cape) (a : Nat) (ha : 1 < a) (h3 : Hoon.capF a = 3) (hS : JugSets co) (hT : JugElems TidyCell co) :
    ∀ past : List Noun, (∀ x ∈ past, LestOf AtomN x) →
      ∀ x, nock (C rfL1 (C (listN past) (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C (A lab) (C data
        (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) rfL1 = some x →
        RfPost (C root (C co (C bt (C ar nw)))) x := by
  intro past
  induction past with
  | nil =>
    intro _ x hX
    have hp : nock (C rfL1 (C (A 0) (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C (A lab) (C data
        (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) rfPrMissParent =
        some (C (A 0) (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrMissParent_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    rw [congrArg (nock (C rfL1 _)) rfL1_eq] at hX
    simp [nock_exec, eqCode, hp] at hX
    subst hX
    exact rfPost_same _ _
  | cons pt tl ih =>
    intro hc x hX
    have hpt := hc pt List.mem_cons_self
    obtain ⟨y1, y2, rfl⟩ := hpt.cell
    have hk := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    obtain ⟨l, hl, hm⟩ := rfSocks_run (C (A lab) (C y1 y2)) rfL1 (C y1 y2) (listN tl) (C cf.toNoun df)
      (C cb (C b1 b2)) (A a) par (A lab) data miss root co (C bt (C ar nw)) bat sam hS
    have h2 := rfL2_post lab y1 y2 rfL1 (C y1 y2) (listN tl) cb b1 b2 par data miss root co bt ar nw
      bat sam df cf a ha h3 hpt hk l
      (fun s hs => by obtain ⟨t, hg, hh⟩ := hm s hs; exact hT _ _ _ _ hg hh)
    rw [congrArg (nock (C rfL1 _)) rfL1_eq] at hX
    simp [nock_exec, eqCode, hl] at hX
    exact h2 x (by simpa [rfT2] using hX)

set_option maxHeartbeats 4000000 in
/-- **What the root registration returns**: a print and `gen`, or `+register-template` at
`~[label]`. -/
theorem rfRoot_post (lab : Nat) (data miss root co bt ar nw bat h d : Noun) (c : Cape) :
    ∀ x, nock (C (C (A 0) (A 0)) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
      (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfRoot = some x →
      RfPost (C root (C co (C bt (C ar nw)))) x := by
  intro x hX
  have hrt := ana_rtArm
  simp only [armtab.«s8/register-template».cax] at hrt
  have hAP := rfAllProd_run (C (A 0) (A 0)) (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat h
    (C root (C co (C bt (C ar nw)))) d c
  rw [rfRoot_eq] at hX
  cases hc : Ca.all c with
  | false =>
    rw [hc] at hAP
    have hp : nock (C (C (A 0) (A 0)) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
        (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfPrLostRoot =
        some (C miss (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrLostRoot_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    simp [nock_exec, hAP, loob, hp] at hX
    subst hX
    exact rfPost_same _ _
  | true =>
    rw [hc] at hAP
    have hp : nock (C (C (A 0) (A 0)) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
        (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfPrAtomRoot =
        some (C miss (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrAtomRoot_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    rcases d with k | ⟨k | ⟨u, v⟩, z⟩
    · simp [nock_exec, hAP, loob, hp] at hX
      subst hX
      exact rfPost_same _ _
    · simp [nock_exec, hAP, loob, hp] at hX
      subst hX
      exact rfPost_same _ _
    · cases ho : nock (C rtBat (C (C (C (A lab) (A 0)) (C (C c.toNoun (C (C u v) z)) (C data
          (C root (C co (C bt (C ar nw))))))) ana)) rtBat with
      | none =>
        have hRt : nock (C (C (A 0) (A 0)) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
            (C (C h (C (C c.toNoun (C (C u v) z)) (C root (C co (C bt (C ar nw)))))) ana)))))) rfRtRoot = none := by
          rw [rfRtRoot_eq]
          simp [nock_exec, hrt, rtArm_eq, ho]
        simp [nock_exec, hAP, loob, hRt] at hX
      | some out =>
        have hRt : nock (C (C (A 0) (A 0)) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
            (C (C h (C (C c.toNoun (C (C u v) z)) (C root (C co (C bt (C ar nw)))))) ana)))))) rfRtRoot =
            some out := by
          rw [rfRtRoot_eq]
          simp [nock_exec, hrt, rtArm_eq, ho]
        simp [nock_exec, hAP, loob, hRt] at hX
        subst hX
        exact ⟨miss, out, rfl, Or.inr ⟨C (A lab) (A 0), _, data, ⟨trivial, rfl⟩,
          by rw [registerTemplateP_bat]; exact ho⟩⟩

set_option maxHeartbeats 4000000 in
/-- **What the child registration returns**: a print and `gen`, or what the loops return over
the parents found in `root` and `batt` (`lest`s of atoms). -/
theorem rfChild_post (lab : Nat) (data miss root co bt ar nw bat h d : Noun) (c : Cape) (a : Nat)
    (hR : JugSets root) (hS : JugSets co) (hB : JugSets bt)
    (hRc : JugElems (LestOf AtomN) root) (hBc : JugElems (LestOf AtomN) bt) (hT : JugElems TidyCell co) :
    ∀ x, nock (C (C (A 0) (C (A 0) (A a))) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
      (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfChild = some x →
      RfPost (C root (C co (C bt (C ar nw)))) x := by
  intro x hX
  have hAx := rfAxT_run (A a) (C (A 0) (C (A 0) (A a))) (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat
    (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) a
  rw [rfChild_eq] at hX
  by_cases hax : 1 < a ∧ Hoon.capF a = 3
  rotate_left
  · rw [decide_eq_false hax] at hAx
    have hp : nock (C (A a) (C (C (A 0) (C (A 0) (A a))) (C (A lab) (C data (C (C miss (C root (C co (C bt (C ar nw)))))
        (C bat (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana))))))) rfPrWeird =
        some (C miss (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrWeird_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    simp [nock_exec, hAx, loob, hp] at hX
    subst hX
    exact rfPost_same _ _
  rw [decide_eq_true hax] at hAx
  have hBF := rfBattF_run (A a) (C (A 0) (C (A 0) (A a))) (A lab) data (C miss (C root (C co (C bt (C ar nw))))) bat
    h (C root (C co (C bt (C ar nw)))) (Sock.mk c d)
  obtain ⟨cb, db, hb⟩ := pullLoop_mk 2 c d
  simp [So.pull, sock_toNoun_mk, hb] at hBF
  have hBT := rfBattT_run (Sock.mk cb db) (A a) (C (A 0) (C (A 0) (A a))) (A lab) data
    (C miss (C root (C co (C bt (C ar nw))))) bat (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
  simp [sock_toNoun_mk] at hBT
  have hpr : ∀ t n, nock (C (C cb.toNoun db) (C (A a) (C (C (A 0) (C (A 0) (A a))) (C (A lab) (C data
      (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
        ana)))))))) (psF 65534 n t (C (A 0) (A 254))) = some (C miss (C root (C co (C bt (C ar nw))))) := by
    intro t n
    exact rf_print_some (by rf_ps) (by simp [nock_exec])
  cases hcb : Ca.all cb with
  | false =>
    rw [hcb] at hBT
    simp [nock_exec, hAx, loob, hBF, hBT, rfPrLostBatt_eq, hpr] at hX
    subst hX
    exact rfPost_same _ _
  | true =>
    rw [hcb] at hBT
    rcases db with k | ⟨b1, b2⟩
    · simp [nock_exec, hAx, loob, hBF, hBT, rfPrAtomBatt_eq, hpr] at hX
      subst hX
      exact rfPost_same _ _
    have hF := rfFore_run (C cb.toNoun (C b1 b2)) (C (A 0) (C (A 0) (A a))) (A lab) data
      (C miss (C root (C co (C bt (C ar nw))))) bat h (C root (C co (C bt (C ar nw)))) a (Sock.mk c d)
    obtain ⟨cf, df, hfo⟩ := pullLoop_mk a c d
    have ha0 : a ≠ 0 := by omega
    simp [So.pull, sock_toNoun_mk, hfo, ha0] at hF
    obtain ⟨l, hP, hm⟩ := rfPast_run (C cb.toNoun (C b1 b2)) (A a) (C (A 0) (C (A 0) (A a))) (A lab) data miss root co
      bt (C ar nw) bat (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) df cf hR hB
    simp only [rfS7] at hP
    have h1 := rfL1_post lab cb.toNoun b1 b2 (C (A 0) (C (A 0) (A a))) data miss root co bt ar nw bat
      (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) df cf a hax.1 hax.2 hS hT l
      (fun y hy => by
        rcases hm y hy with ⟨k, t, hg, hh⟩ | ⟨k, t, hg, hh⟩
        · exact hRc _ _ _ _ hg hh
        · exact hBc _ _ _ _ hg hh)
    simp [nock_exec, hAx, loob, hBF, hBT, hF, hP] at hX
    exact h1 x hX

set_option maxHeartbeats 4000000 in
/-- **What `+register-fast` returns** from registrations in `RegsOK`, on any two socks. -/
theorem regFast_post (h f : Sock) (r x : Noun) (hr : RegsOK r) (hX : regFastRun h f r = some x) : RfPost r x := by
  obtain ⟨root, co, bt, ar, nw, rfl, hR, hS, hB, hA, hK, hRc, hBc, hT⟩ := hr
  unfold regFastRun at hX
  rw [← rfBat_pill, congrArg (nock (C rfBat _)) rfBat_eq] at hX
  rcases h with _ | ⟨hc, hd⟩
  · simp [nock_exec, Sock.toNoun, Tag.void, eqCode] at hX
    subst hX
    exact rfPost_same _ _
  rcases f with _ | ⟨c, d⟩
  · simp [nock_exec, Sock.toNoun, Tag.void, eqCode] at hX
    subst hX
    exact rfPost_same _ _
  have hAC := rfAllClue_run (C (A 1) (C root (C co (C bt (C ar nw))))) rfBat (Sock.mk c d).toNoun
    (C root (C co (C bt (C ar nw)))) hd hc
  simp only [sock_toNoun_mk] at hAC hX
  have hpr : ∀ S t n X Y, slot? X S = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C psSam psCtx)) →
      slot? Y (C (C (C (A 0) (A 6)) (C (A 0) layer2)) S) = some (C (A 1) (C root (C co (C bt (C ar nw))))) →
      nock S (psF X n t (C (A 0) (A Y))) = some (C (A 1) (C root (C co (C bt (C ar nw))))) := by
    intro S t n X Y h1 h2
    rw [rf_print _ _ _ _ _ h1]
    simp [nock_exec, h2]
  cases hca : Ca.all hc with
  | false =>
    rw [hca] at hAC
    have hp := hpr (C (C (A 1) (C root (C co (C bt (C ar nw))))) (C rfBat (C (C (C hc.toNoun hd) (C (C c.toNoun d)
      (C root (C co (C bt (C ar nw)))))) ana))) rfTrLostClue 3 2046 6 (by rf_ps) (by simp [nock_exec])
    simp [nock_exec, eqCode, hAC, loob, rfPrLostClue_eq, hp] at hX
    subst hX
    exact rfPost_same _ _
  | true =>
    rw [hca] at hAC
    obtain ⟨b, hCT, hb⟩ := rfClueT_run (C (C (A 1) (C root (C co (C bt (C ar nw))))) (C rfBat (C (C (C hc.toNoun hd)
      (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana))) hd
    cases b with
    | false =>
      have hp := hpr (C hd (C (C (A 1) (C root (C co (C bt (C ar nw))))) (C rfBat (C (C (C hc.toNoun hd)
        (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))) rfTrBadClue 3 4094 14 (by rf_ps)
        (by simp [nock_exec])
      simp [nock_exec, eqCode, hAC, loob, hCT, rfPrBadClue_eq, hp] at hX
      subst hX
      exact rfPost_same _ _
    | true =>
      obtain ⟨name, dad, rest, rfl, hn, -⟩ := hb rfl
      obtain ⟨lab, hL⟩ := rfLabel_ana name (C dad rest) (C (A 1) (C root (C co (C bt (C ar nw))))) rfBat
        (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) hn
      obtain ⟨sn, hSn, hsn⟩ := rfSane_run lab (C name (C dad rest)) (C (A 1) (C root (C co (C bt (C ar nw)))))
        rfBat (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
      rcases hsn with rfl | rfl
      rotate_left
      · have hp := hpr (C (A lab) (C (C name (C dad rest)) (C (C (A 1) (C root (C co (C bt (C ar nw))))) (C rfBat
          (C (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))
          rfTrInsane 3 8190 30 (by rf_ps) (by simp [nock_exec])
        simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, rfPrInsane_eq, hp] at hX
        subst hX
        exact rfPost_same _ _
      obtain ⟨pa, hPa, hpa⟩ := rfParent_run (A lab) name dad rest (C (A 1) (C root (C co (C bt (C ar nw)))))
        rfBat (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
      rcases hpa with rfl | rfl | ⟨p, rfl⟩
      · have hp := hpr (C (A 0) (C (A lab) (C (C name (C dad rest)) (C (C (A 1) (C root (C co (C bt (C ar nw)))))
          (C rfBat (C (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
            ana)))))) rfTrParent 3 16382 62 (by rf_ps) (by simp [nock_exec])
        simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, hPa, rfPrParent_eq, hp] at hX
        subst hX
        exact rfPost_same _ _
      · have h0 := rfRoot_post lab (C name (C dad rest)) (A 1) root co bt ar nw rfBat
          (C hc.toNoun (C name (C dad rest))) d c
        simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, hPa] at hX
        exact h0 x hX
      · have h0 := rfChild_post lab (C name (C dad rest)) (A 1) root co bt ar nw rfBat
          (C hc.toNoun (C name (C dad rest))) d c p hR hS hB hRc hBc hT
        simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, hPa] at hX
        exact h0 x hX

/-- **Every return of the pill's `+register-fast` from `RegsOK` registrations has `RegsOK`
registrations**, on any two socks: the path it registers at is a `lest` of atoms
(`regFast_post`), where `+register-template` keeps `RegsOK` (`registerTemplateP_regsOK`). -/
theorem regFast_keeps_ok : RegFastKeep RegsOK := by
  intro h f r b r' hr e
  obtain ⟨m, r'', hx, hc⟩ := regFast_post h f r _ hr e
  simp only [Noun.cell.injEq] at hx
  obtain ⟨-, rfl⟩ := hx
  rcases hc with rfl | ⟨pax, tem, clue, hp, ht⟩
  · exact hr
  · exact registerTemplateP_regsOK hp.listOf hp.cell hr ht

/-- **`AnaRegsGood`** for every `env` whose `registerFast` is the pill's decoded run: no
hypothesis is left. -/
theorem anaRegsGood_pill (env : SkaModel.Ana.Env Noun) (he : env.registerFast = registerFastP) : AnaRegsGood env :=
  anaRegsGood_of_fast env he regFast_keeps_ok

end Compiler
end Formalization
