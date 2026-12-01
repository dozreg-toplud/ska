import lemmas.Compiler.RegisterFastRet
import lemmas.Compiler.RegisterFastOK
import lemmas.Compiler.Axes
import lemmas.Ska.Bake
import lemmas.Ska.PassMeasureT
import lemmas.Ska.SofModel

/-!
# `+register-fast` returns (track F, `regFastRet : RegFastRet RegsGood`)

The pill's gate `+register-fast` returns, with no crash and no loop, on tidy socks at
registrations in `RegsGood`.  The parts, on the cuts of `RegisterFastCut.lean` (the gate) and of
`PokeLinkRegTem.lean` (P's cut of `+register-template` and `+index-arms`):

* the models answer: `hugeMk_some` (`+huge:so` on tidy socks), `darn_child` (`+darn:so` of the
  child registration, at an axis in the tail: `[[& r] [batt d]]`), `normCD_tem` (the normalize
  trap keeps a known head);
* **`rtBat_ret`**: `+register-template` returns on a tidy template whose head is a known cell,
  where the template is all known or the path is not `[* ~]` (the `?>` of its root branch): the
  normalize trap is `normCD` (`rtNormBat_run`), `+index-arms` returns (`idxTrap_ret`, by induction
  on the battery), the branch on the path (`rtTail_ret`);
* the loops: `rfL2_ret` (`sock-loop`, by induction on `socks`, generic in the battery of the
  outer loop) and `rfL1_ret` (`past-loop`, by induction on `past`);
* `rfChild_ret`, `rfRoot_ret`, `rfBat_ret`: the gate's battery, and `regFastRet`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel

/-! ## The models answer -/

theorem tidyC_hed {c : Cape} {x y : Noun} (h : TidyC c (C x y)) : TidyC (Ca.hed c) x := by
  cases c with
  | yes => trivial
  | no => cases h
  | cell l r => exact h.2.1

theorem tidyC_tel {c : Cape} {x y : Noun} (h : TidyC c (C x y)) : TidyC (Ca.tel c) y := by
  cases c with
  | yes => trivial
  | no => cases h
  | cell l r => exact h.2.2

/-- **`+huge:so` answers on tidy socks** (its crashes are a cell cape over an atom, and a cell of
data under `|`). -/
theorem hugeMk_some : ∀ (d1 : Noun) (c1 c2 : Cape) (d2 : Noun), TidyC c1 d1 → TidyC c2 d2 →
    ∃ b, So.hugeMk c1 d1 c2 d2 = some b := by
  intro d1
  induction d1 with
  | atom a =>
    intro c1 c2 d2 h1 h2
    rw [So.hugeMk.eq_def]
    split
    · exact ⟨_, rfl⟩
    · cases c1 with
      | cell l r => exact False.elim h1
      | no => exact ⟨_, rfl⟩
      | yes => exact ⟨_, rfl⟩
  | cell x y ihx ihy =>
    intro c1 c2 d2 h1 h2
    rw [So.hugeMk.eq_def]
    split
    · exact ⟨_, rfl⟩
    · cases d2 with
      | atom b =>
        cases c2 with
        | cell l r => exact False.elim h2
        | no =>
          have : c1 ≠ Cape.no := fun e => by subst e; cases h1
          exact ⟨false, by simp [this]⟩
        | yes =>
          have : c1 ≠ Cape.no := fun e => by subst e; cases h1
          exact ⟨false, by simp [this]⟩
      | cell u v =>
        obtain ⟨l, hl⟩ := ihx (Ca.hed c1) (Ca.hed c2) u (tidyC_hed h1) (tidyC_hed h2)
        obtain ⟨r, hr⟩ := ihy (Ca.tel c1) (Ca.tel c2) v (tidyC_tel h1) (tidyC_tel h2)
        cases l with
        | false => exact ⟨false, by simp [hl]⟩
        | true => exact ⟨r, by simp [hl, hr]⟩

theorem knit_ne_void {a b : Sock} (ha : a ≠ Sock.void) (hb : b ≠ Sock.void) :
    So.knit a b ≠ Sock.void := by
  cases a with
  | void => exact absurd rfl ha
  | mk l d1 =>
    cases b with
    | void => exact absurd rfl hb
    | mk r d2 =>
      simp only [So.knit]
      split <;> simp [Sock.dunno]

/-- **The downward loop of `+darn:so` answers** at an axis that is not `0`, on socks that are not
`%void`: the upward loop on a sock that is not `%void`. -/
theorem darnDown_some : ∀ (ax : Nat) (one two : Sock) (acc : List (Nat × Sock)), 1 ≤ ax →
    one ≠ Sock.void → two ≠ Sock.void →
    ∃ x, x ≠ Sock.void ∧ So.darnDown one ax two acc = some (So.darnUp x acc) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro one two acc h1 ho ht
  rw [So.darnDown]
  split
  · exact ⟨two, ht, rfl⟩
  · rename_i hs
    have h2 : 2 ≤ ax := by
      rcases Nat.lt_or_ge ax 2 with h | h
      · exact absurd (Or.inl (by omega)) hs
      · exact h
    rw [if_neg (show ¬ ax = 0 by omega)]
    split
    · obtain ⟨x, hx, e⟩ := ih (mas ax) (mas_lt ax h2) (So.hed one) two ((2, So.tel one) :: acc)
        (mas_pos ax h2) (Comp.so_hed_ne_void ho) ht
      exact ⟨So.knit x (So.tel one), knit_ne_void hx (Comp.so_tel_ne_void ho), by rw [e, darnUp_eq, if_pos rfl]⟩
    · obtain ⟨x, hx, e⟩ := ih (mas ax) (mas_lt ax h2) (So.tel one) two ((3, So.hed one) :: acc)
        (mas_pos ax h2) (Comp.so_tel_ne_void ho) ht
      exact ⟨So.knit (So.hed one) x, knit_ne_void (Comp.so_hed_ne_void ho) hx,
        by rw [e, darnUp_eq, if_neg (show ¬ (3 : Nat) = 2 by decide)]⟩

/-- **`+darn:so` of the child registration**: `[[& |] batt ~]` edited at an axis in its tail with
a sock that is not `%void` is `[[& r] batt d]`. -/
theorem darn_child (db d : Noun) (c : Cape) (a : Nat) (h1 : 1 < a) (h3 : Hoon.capF a = 3) :
    ∃ r d2, So.darn (.mk (.cell .yes .no) (C db (A 0))) a (.mk c d) =
      some (.mk (.cell .yes r) (C db d2)) := by
  have hc : SkaModel.cap a ≠ 2 := by rw [← capF_eq_cap, h3]; decide
  have h1' : a ≠ 1 := by omega
  have h0 : a ≠ 0 := by omega
  obtain ⟨x, hx, e⟩ := darnDown_some (SkaModel.mas a) (Sock.mk Cape.no (A 0)) (.mk c d)
    [(3, Sock.mk Cape.yes db)] (mas_pos a h1) (by simp) (by simp)
  cases x with
  | void => exact absurd rfl hx
  | mk r d2 =>
    refine ⟨r, d2, ?_⟩
    unfold So.darn
    rw [So.darnDown]
    simp [h1', h0, hc, Sock.isNo, So.tel, So.hed, e, darnUp_eq, So.darnUp, So.knit, Ca.con]

theorem normCD_some : ∀ (c : Cape) (d : Noun), TidyC c d → ∃ p, Bake.normCD c d = some p
  | Cape.no, _, _ => ⟨_, rfl⟩
  | Cape.yes, _, _ => ⟨_, rfl⟩
  | Cape.cell _ _, Noun.atom _, h => False.elim h
  | Cape.cell l r, Noun.cell x y, h => by
    obtain ⟨p, hp⟩ := normCD_some l x h.2.1
    obtain ⟨q, hq⟩ := normCD_some r y h.2.2
    simp [Bake.normCD, hp, hq]

theorem normCD_all : ∀ (c : Cape) (d : Noun), TidyC c d → Ca.all c = true →
    Bake.normCD c d = some (Cape.yes, d)
  | Cape.no, _, _, ha => by simp [Ca.all] at ha
  | Cape.yes, _, _, _ => rfl
  | Cape.cell _ _, Noun.atom _, h, _ => False.elim h
  | Cape.cell l r, Noun.cell x y, h, ha => by
    simp only [Ca.all, Bool.and_eq_true] at ha
    simp [Bake.normCD, normCD_all l x h.2.1 ha.1, normCD_all r y h.2.2 ha.2]

/-- **The normalize trap keeps a known head**: on a tidy template `[[x y] z]` that is all known,
or whose head is, the normalized one is `[& [x y] z]` (where all is known) or `[[& r] [x y] z']`. -/
theorem normCD_tem {c : Cape} {x y z : Noun} (ht : TidyC c (C (C x y) z))
    (hc : Ca.all c = true ∨ ∃ c2, c = Cape.cell Cape.yes c2) :
    ∃ c' z', Bake.normCD c (C (C x y) z) = some (c', C (C x y) z') ∧
      (c' = Cape.yes ∨ ∃ r, c' = Cape.cell Cape.yes r) ∧ (Ca.all c = true → c' = Cape.yes) := by
  by_cases ha : Ca.all c = true
  · exact ⟨Cape.yes, z, normCD_all c _ ht ha, Or.inl rfl, fun _ => rfl⟩
  · rcases hc with hc | ⟨c2, rfl⟩
    · exact absurd hc ha
    · obtain ⟨q, hq⟩ := normCD_some c2 z ht.2.2
      by_cases hy : q.1 = Cape.yes
      · exact ⟨Cape.yes, q.2, by simp [Bake.normCD, hq, hy], Or.inl rfl, fun _ => rfl⟩
      · have hy' : ¬ Cape.yes = q.1 := fun e => hy e.symm
        exact ⟨Cape.cell Cape.yes q.1, q.2, by simp [Bake.normCD, hq, hy'], Or.inr ⟨_, rfl⟩,
          fun h => absurd h ha⟩

/-! ## `+index-arms` returns -/

set_option maxHeartbeats 2000000 in
/-- **The trap of `+index-arms` returns** on a jug of sets: it puts `batt` to `pax`, then recurs
on the head of `batt` where that is a cell, then on the tail where that is a cell (induction on
`batt`; P's `idxTrap_sets` for the jug between the calls). -/
theorem idxTrap_ret (G pax : Noun) (batt : Noun) : ∀ ar : Noun, JugSets ar →
    ∃ ix, nock (C idxTrap (C G (C (C batt (C pax ar)) ana))) idxTrap = some ix := by
  induction batt with
  | atom a =>
    intro ar hA
    obtain ⟨ar1, e⟩ := juPutF_sets_some (b := A a) (c := pax) hA
    have hput := ju_put_gate layer2 juIn_layer2 (A a) pax ar ar1 e
    refine ⟨ar1, ?_⟩
    rw [congrArg (nock (C idxTrap _)) idxTrap_eq]
    simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput]
  | cell x z ihx ihz =>
    intro ar hA
    obtain ⟨ar1, e⟩ := juPutF_sets_some (b := C x z) (c := pax) hA
    have hput := ju_put_gate layer2 juIn_layer2 (C x z) pax ar ar1 e
    have h1 := jugSets_put hA e
    cases x with
    | atom a =>
      refine ⟨ar1, ?_⟩
      rw [congrArg (nock (C idxTrap _)) idxTrap_eq]
      simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput]
    | cell x1 x2 =>
      obtain ⟨ar2, e2⟩ := ihx ar1 h1
      have h2 := idxTrap_sets G pax _ ar1 ar2 h1 e2
      cases z with
      | atom b =>
        refine ⟨ar2, ?_⟩
        rw [congrArg (nock (C idxTrap _)) idxTrap_eq]
        simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, e2]
      | cell z1 z2 =>
        obtain ⟨ar3, e3⟩ := ihz ar2 h2
        refine ⟨ar3, ?_⟩
        rw [congrArg (nock (C idxTrap _)) idxTrap_eq]
        simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, e2, e3]

set_option maxHeartbeats 2000000 in
/-- **The gate of `+index-arms` returns** on a jug of sets. -/
theorem idxBat_ret (batt pax ar : Noun) (hA : JugSets ar) :
    ∃ ix, nock (C idxBat (C (C batt (C pax ar)) ana)) idxBat = some ix := by
  obtain ⟨b, hb⟩ := juHasF_sets_some (b := batt) (c := pax) hA
  have hhas := ju_has_gate layer2 juIn_layer2 batt pax ar b hb
  cases b with
  | true =>
    refine ⟨ar, ?_⟩
    rw [congrArg (nock (C idxBat _)) idxBat_eq]
    simp [nock_exec, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob]
  | false =>
    obtain ⟨ix, e⟩ := idxTrap_ret idxBat pax batt ar hA
    refine ⟨ix, ?_⟩
    rw [congrArg (nock (C idxBat _)) idxBat_eq]
    simp [nock_exec, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob, e]

/-! ## `+register-template` returns -/

/-- **`(index-arms data.batt pax arms.reg)`** returns where `batt` is a cell and `arms` a jug of
sets. -/
theorem rtIdx_ret (bc bd B pax t clue r1 co r3 ar nw : Noun) (hA : JugSets ar) :
    ∃ ix, nock (C (C bc bd) (C B (C (C pax (C t (C clue (C r1 (C co (C r3 (C ar nw))))))) ana))) rtIdx =
      some ix := by
  obtain ⟨ix, e⟩ := idxBat_ret bd pax ar hA
  refine ⟨ix, ?_⟩
  rw [rtIdx_eq]
  simp [nock_exec, ana_idxArm, idxArm_eq, e]

/-- **`(hed:so tem)`**: `+so` and its `hed` from the library core in `ana`. -/
theorem rtHed_run (B pax clue reg d : Noun) (c : Cape) :
    nock (C B (C (C pax (C (C c.toNoun d) (C clue reg))) ana)) rtHed =
      some (So.hed (Sock.mk c d)).toNoun := by
  have e := fun ctx => so_hed_gate ctx (Sock.mk c d)
  simp only [sock_toNoun_mk] at e
  rw [rtHed_eq]
  simp [nock_exec, so.lib.arm_at, so_lib_arm, so.hed.arm_at, so_hed_arm, e]

/-- **`&(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))`** on a sock with a cell of data. -/
theorem rtTest_run (x y B sam : Noun) (c : Cape) :
    nock (C (C c.toNoun (C x y)) (C B (C sam ana))) rtTest = some (loob (Ca.all c)) := by
  rw [rtTest_eq]
  cases hc : Ca.all c <;>
    simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm,
      ca_all_gate, hc, loob]

/-- **`(all:ca cape.tem)`**. -/
theorem rtAllT_run (bt B pax d rest : Noun) (c : Cape) :
    nock (C bt (C B (C (C pax (C (C c.toNoun d) rest)) ana))) rtAllT = some (loob (Ca.all c)) := by
  rw [rtAllT_eq]
  simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm,
    ca_all_gate]

set_option maxHeartbeats 2000000 in
/-- **`(~(put ju batt.reg) data.batt pax)`** where `batt` is a cell (forward; P's `rtBatt_run`
reads it back). -/
theorem rtBatt_ret {bc bd B pax t clue r1 co r3 ix nw r3' : Noun} (h : juPutF mugF bd pax r3 = some r3') :
    nock (C (C bc bd) (C B (C (C pax (C t (C clue (C r1 (C co (C r3 (C ix nw))))))) ana))) rtBatt =
      some r3' := by
  have hput := ju_put_gate layer2 juIn_layer2 bd pax r3 r3' h
  rw [rtBatt_eq]
  simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput]

set_option maxHeartbeats 2000000 in
/-- **The branch on `pax` returns** where `batt` is a cell, `root` and `batt` of the regs jugs of
sets, and the template is all known or the path is not `[* ~]` (the `?>` of the root branch). -/
theorem rtTail_ret (bc bd B pax clue r1 co r3 ix nw d : Noun) (c : Cape) (hR : JugSets r1)
    (hB : JugSets r3) (hp : Ca.all c = true ∨ ∀ p, pax ≠ C p (A 0)) :
    ∃ out, nock (C (C bc bd) (C B (C (C pax (C (C c.toNoun d) (C clue (C r1 (C co (C r3 (C ix nw)))))))
      ana))) rtTail = some out := by
  obtain ⟨r1', e1⟩ := juPutF_sets_some (b := d) (c := pax) hR
  obtain ⟨r3', e3⟩ := juPutF_sets_some (b := bd) (c := pax) hB
  have hr := rtRoot_run (bt := C bc bd) (B := B) (tc := c.toNoun) (clue := clue) (co := co) (r3 := r3)
    (ix := ix) (nw := nw) e1
  have hb := rtBatt_ret (bc := bc) (B := B) (t := C c.toNoun d) (clue := clue) (r1 := r1) (co := co)
    (ix := ix) (nw := nw) e3
  have ha := rtAllT_run (C bc bd) B pax d (C clue (C r1 (C co (C r3 (C ix nw))))) c
  rw [rtTail_eq]
  rcases pax with k | ⟨p, k | ⟨q1, q2⟩⟩
  · simp [nock_exec, hb]
  · by_cases hk : k = 0
    · subst hk
      have hc : Ca.all c = true := hp.resolve_right fun h => h p rfl
      rw [hc] at ha
      simp [nock_exec, eqCode, ha, hr, loob]
    · simp [nock_exec, eqCode, hb, Ne.symm hk]
  · simp [nock_exec, eqCode, hb]

set_option maxHeartbeats 4000000 in
/-- **`+register-template` returns** (its battery, any head `B` of the subject) on regs of four
jugs of sets and a tidy template `[[x y] z]`: all known, or its head known and the path not
`[* ~]`.  These are its three `?>`: the template is a cell, `(hed:so tem)` after the normalize
trap is a known cell (`normCD_tem`), and at a path `[* ~]` the template is all known. -/
theorem rtBat_ret (B pax clue r1 co r3 ar nw x y z : Noun) (c : Cape)
    (hR : JugSets r1) (hS : JugSets co) (hB : JugSets r3) (hA : JugSets ar)
    (ht : TidyC c (C (C x y) z))
    (hc : Ca.all c = true ∨ ((∃ c2, c = Cape.cell Cape.yes c2) ∧ ∀ p, pax ≠ C p (A 0))) :
    ∃ out, nock (C B (C (C pax (C (C c.toNoun (C (C x y) z)) (C clue (C r1 (C co (C r3 (C ar nw)))))))
      ana)) rtBat = some out := by
  obtain ⟨c', z', hn, hc', hall⟩ := normCD_tem ht (hc.imp_right And.left)
  have hN := rtNorm_run B pax clue (C r1 (C co (C r3 (C ar nw)))) (C (C x y) z) c
  rw [hn] at hN
  simp only [Option.map_some] at hN
  obtain ⟨b, hb⟩ := juHasF_sets_some (b := pax) (c := C c'.toNoun (C (C x y) z')) hS
  have hhas := ju_has_gate layer2 juIn_layer2 pax (C c'.toNoun (C (C x y) z')) co b hb
  cases b with
  | true =>
    refine ⟨C r1 (C co (C r3 (C ar nw))), ?_⟩
    rw [rtBat_eq]
    simp [nock_exec, hN, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob]
  | false =>
    obtain ⟨co', hco'⟩ := juPutF_sets_some (b := pax) (c := C c'.toNoun (C (C x y) z')) hS
    have hput := ju_put_gate layer2 juIn_layer2 pax (C c'.toNoun (C (C x y) z')) co co' hco'
    have hH : nock (C B (C (C pax (C (C c'.toNoun (C (C x y) z')) (C clue (C r1 (C co (C r3 (C ar nw)))))))
        ana)) rtHed = some (C (A 0) (C x y)) := by
      rw [rtHed_run]
      rcases hc' with rfl | ⟨r, rfl⟩ <;> rfl
    have hT := rtTest_run x y B (C pax (C (C c'.toNoun (C (C x y) z')) (C clue (C r1 (C co (C r3 (C ar nw)))))))
      Cape.yes
    simp only [Cape.toNoun, Ca.all, loob] at hT
    obtain ⟨ix, hix⟩ := rtIdx_ret (A 0) (C x y) B pax (C c'.toNoun (C (C x y) z')) clue r1 co' r3 ar
      (C (C pax (C (C c'.toNoun (C (C x y) z')) clue)) nw) hA
    obtain ⟨out, ho⟩ := rtTail_ret (A 0) (C x y) B pax clue r1 co' r3 ix
      (C (C pax (C (C c'.toNoun (C (C x y) z')) clue)) nw) (C (C x y) z') c' hR hB
      (hc.elim (fun h => Or.inl (by rw [hall h]; rfl)) (fun h => Or.inr h.2))
    refine ⟨out, ?_⟩
    rw [rtBat_eq]
    simp [nock_exec, hN, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob, hH, hT,
      ju.put.arm_at, ju_put_arm, hput, hix, ho]

/-! ## The loops of the child registration -/

/-- **A print of the gate returns what its `g` returns**: `print-ska` of `ana` at the axis `X` of
the subject. -/
theorem rf_print (S t g : Noun) (X n : Nat)
    (h : slot? X S = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C psSam psCtx))) :
    nock S (psF X n t g) = nock (C (C (C (A 0) (A 6)) (C (A 0) layer2)) S) g :=
  ps_run S psSam psCtx layer2 t g X n h ps_ctx_l2 same_at

/-- `slot? X S = some (the gate print-ska)` for a subject `S` that ends in `ana`: the path is
computed down to `ana` (kept closed), where `cg_ps_at` answers. -/
macro "rf_ps" : tactic =>
  `(tactic| (
      try dsimp only [rfT2]
      have hps := cg_ps_at
      revert hps
      generalize ana = K
      intro hps
      simp [nock_exec, hps]))

theorem rf_print_some {S t g x : Noun} {X n : Nat}
    (h : slot? X S = some (C (C (A 9) (C (A 97710) (C (A 0) (A 255)))) (C psSam psCtx)))
    (hg : nock (C (C (C (A 0) (A 6)) (C (A 0) layer2)) S) g = some x) : nock S (psF X n t g) = some x :=
  (rf_print S t g X n h).trans hg

theorem pullLoop_mk : ∀ (axe : Nat) (c : Cape) (d : Noun), ∃ c' d', So.pullLoop c d axe = Sock.mk c' d' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro c d
  rw [So.pullLoop.eq_def]
  split
  · exact ⟨_, _, rfl⟩
  · split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · split
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _
          · exact ih _ (mas_lt axe (by omega)) _ _
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _
          · exact ih _ (mas_lt axe (by omega)) _ _

set_option maxHeartbeats 4000000 in
/-- **`sock-loop` returns**, by induction on `socks` (tidy sock cells): at the end of the list it
reruns the battery `l1` of the outer loop on `t.past` (assumed to return, `hk`); a sock that does
not nest goes on; one that does is put under the parent's axis (`darn_child`) and registered
(`rtBat_ret` at a path `[label i.past]` with `i.past` a cell). -/
theorem rfL2_ret (lab y1 y2 l1 pt pastT cb b1 b2 par data miss root co bt ar nw bat sam df : Noun)
    (cf : Cape) (a : Nat) (ha : 1 < a) (h3 : Hoon.capF a = 3) (hf : TidyC cf df)
    (hR : JugSets root) (hS : JugSets co) (hB : JugSets bt) (hA : JugSets ar)
    (hk : ∃ x, nock (C l1 (C pastT (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C lab (C data
      (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) l1 = some x) :
    ∀ socks : List Noun, (∀ s ∈ socks, TidyCell s) →
      ∃ x, nock (rfT2 rfL2 (listN socks) (C lab (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df) (C cb (C b1 b2))
        (A a) par lab data (C miss (C root (C co (C bt (C ar nw))))) bat sam) rfL2 = some x := by
  have hrt := ana_rtArm
  simp only [armtab.«s8/register-template».cax] at hrt
  intro socks
  induction socks with
  | nil =>
    intro _
    obtain ⟨x, hx⟩ := hk
    have hp : nock (rfT2 rfL2 (A 0) (C lab (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df) (C cb (C b1 b2))
        (A a) par lab data (C miss (C root (C co (C bt (C ar nw))))) bat sam) rfPrMissPath = some x := by
      rw [rfPrMissPath_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec, hx])
    refine ⟨x, ?_⟩
    rw [congrArg (nock (C rfL2 _)) rfL2_eq]
    simp [nock_exec, eqCode, hp]
  | cons s st ih =>
    intro hs
    obtain ⟨sc, sd, rfl, hsd⟩ := hs s List.mem_cons_self
    obtain ⟨x, hx⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hH := rfHuge_run rfL2 (listN st) (C lab (C y1 y2)) l1 (C pt pastT) (C cb (C b1 b2)) (A a) par lab
      data (C miss (C root (C co (C bt (C ar nw))))) bat sam (Sock.mk sc sd) (Sock.mk cf df)
    obtain ⟨b, hb⟩ := hugeMk_some sd sc cf df hsd hf
    have hb' : So.huge (Sock.mk sc sd) (Sock.mk cf df) = some b := hb
    rw [hb'] at hH
    simp only [Option.map_some, sock_toNoun_mk] at hH
    cases b with
    | false =>
      refine ⟨x, ?_⟩
      rw [congrArg (nock (C rfL2 _)) rfL2_eq]
      simp [nock_exec, eqCode, hH, loob, hx]
    | true =>
      obtain ⟨r, d2, hd⟩ := darn_child (C b1 b2) sd sc a ha h3
      have hD := rfDarn_run rfL2 (listN st) (C lab (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df) cb (C b1 b2)
        par lab data (C miss (C root (C co (C bt (C ar nw))))) bat sam a (Sock.mk sc sd)
      rw [hd] at hD
      simp only [Option.map_some, sock_toNoun_mk, Cape.toNoun] at hD
      have htd : TidyC (Cape.cell Cape.yes r) (C (C b1 b2) d2) :=
        tidy_darn (one := Sock.mk (Cape.cell Cape.yes Cape.no) (C (C b1 b2) (A 0))) (two := Sock.mk sc sd)
          ⟨by simp, trivial, rfl⟩ hsd hd
      obtain ⟨out, ho⟩ := rtBat_ret rtBat (C lab (C y1 y2)) data root co bt ar nw b1 b2 d2
        (Cape.cell Cape.yes r) hR hS hB hA htd (Or.inr ⟨⟨r, rfl⟩, fun p h => by cases h⟩)
      simp only [Cape.toNoun] at ho
      have hM : nock (C (C (C (A 0) r.toNoun) (C (C b1 b2) d2))
          (rfT2 rfL2 (C (C sc.toNoun sd) (listN st)) (C lab (C y1 y2)) l1 (C pt pastT) (C cf.toNoun df)
            (C cb (C b1 b2)) (A a) par lab data (C miss (C root (C co (C bt (C ar nw))))) bat sam))
          rfPrMatched = some (C miss out) := by
        rw [rfPrMatched_eq]
        exact rf_print_some (by rf_ps) (by simp [nock_exec, rfRtChild, hrt, rtArm_eq, ho])
      refine ⟨C miss out, ?_⟩
      rw [congrArg (nock (C rfL2 _)) rfL2_eq]
      simp [nock_exec, eqCode, hH, loob, hD, hM]

set_option maxHeartbeats 4000000 in
/-- **`past-loop` returns**, by induction on `past` (paths that are cells): at the end it answers
`gen(miss &)`; else it runs `sock-loop` on the socks of `core` at `i.past` (tidy sock cells). -/
theorem rfL1_ret (cb b1 b2 par lab data miss root co bt ar nw bat sam df : Noun)
    (cf : Cape) (a : Nat) (ha : 1 < a) (h3 : Hoon.capF a = 3) (hf : TidyC cf df)
    (hR : JugSets root) (hS : JugSets co) (hB : JugSets bt) (hA : JugSets ar)
    (hT : JugElems TidyCell co) :
    ∀ past : List Noun, (∀ x ∈ past, CellN x) →
      ∃ x, nock (C rfL1 (C (listN past) (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C lab (C data
        (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) rfL1 = some x := by
  intro past
  induction past with
  | nil =>
    intro _
    have hp : nock (C rfL1 (C (A 0) (C (C cf.toNoun df) (C (C cb (C b1 b2)) (C (A a) (C par (C lab (C data
        (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C sam ana))))))))))) rfPrMissParent =
        some (C (A 0) (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrMissParent_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    refine ⟨C (A 0) (C root (C co (C bt (C ar nw)))), ?_⟩
    rw [congrArg (nock (C rfL1 _)) rfL1_eq]
    simp [nock_exec, eqCode, hp]
  | cons pt tl ih =>
    intro hc
    obtain ⟨y1, y2, rfl⟩ := hc pt List.mem_cons_self
    have hk := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    obtain ⟨l, hl, hm⟩ := rfSocks_run (C lab (C y1 y2)) rfL1 (C y1 y2) (listN tl) (C cf.toNoun df)
      (C cb (C b1 b2)) (A a) par lab data miss root co (C bt (C ar nw)) bat sam hS
    obtain ⟨x, hx⟩ := rfL2_ret lab y1 y2 rfL1 (C y1 y2) (listN tl) cb b1 b2 par data miss root co bt ar nw
      bat sam df cf a ha h3 hf hR hS hB hA hk l
      (fun s hs => by obtain ⟨t, hg, hh⟩ := hm s hs; exact hT _ _ _ _ hg hh)
    refine ⟨x, ?_⟩
    rw [congrArg (nock (C rfL1 _)) rfL1_eq]
    simp [nock_exec, eqCode, hl, hx]

/-! ## The gate -/

/-- **`(all:ca cape.prod)`** of the root registration. -/
theorem rfAllProd_run (par lab data gen bat h r d : Noun) (c : Cape) :
    nock (C par (C lab (C data (C gen (C bat (C (C h (C (C c.toNoun d) r)) ana)))))) rfAllProd =
      some (loob (Ca.all c)) := by
  rw [rfAllProd_eq]
  simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm,
    ca_all_gate]

set_option maxHeartbeats 4000000 in
/-- **The root registration returns**: a print and `gen`, or `+register-template` at `~[label]`
on a product that is all known with a cell for its battery. -/
theorem rfRoot_ret (lab data miss root co bt ar nw bat h d : Noun) (c : Cape) (hf : TidyC c d)
    (hR : JugSets root) (hS : JugSets co) (hB : JugSets bt) (hA : JugSets ar) :
    ∃ x, nock (C (C (A 0) (A 0)) (C lab (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
      (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfRoot = some x := by
  have hrt := ana_rtArm
  simp only [armtab.«s8/register-template».cax] at hrt
  have hAP := rfAllProd_run (C (A 0) (A 0)) lab data (C miss (C root (C co (C bt (C ar nw))))) bat h
    (C root (C co (C bt (C ar nw)))) d c
  rw [rfRoot_eq]
  cases hc : Ca.all c with
  | false =>
    rw [hc] at hAP
    have hp : nock (C (C (A 0) (A 0)) (C lab (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
        (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfPrLostRoot =
        some (C miss (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrLostRoot_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    simp [nock_exec, hAP, loob, hp]
  | true =>
    rw [hc] at hAP
    have hp : nock (C (C (A 0) (A 0)) (C lab (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
        (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfPrAtomRoot =
        some (C miss (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrAtomRoot_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    rcases d with k | ⟨k | ⟨x, y⟩, z⟩
    · simp [nock_exec, hAP, loob, hp]
    · simp [nock_exec, hAP, loob, hp]
    · obtain ⟨out, ho⟩ := rtBat_ret rtBat (C lab (A 0)) data root co bt ar nw x y z c hR hS hB hA hf
        (Or.inl hc)
      have hRt : nock (C (C (A 0) (A 0)) (C lab (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
          (C (C h (C (C c.toNoun (C (C x y) z)) (C root (C co (C bt (C ar nw)))))) ana)))))) rfRtRoot =
          some out := by
        rw [rfRtRoot_eq]
        simp [nock_exec, hrt, rtArm_eq, ho]
      simp [nock_exec, hAP, loob, hRt]

set_option maxHeartbeats 4000000 in
/-- **The child registration returns**: a print and `gen`, or the loops over the parents found
in `root` and `batt` (paths that are cells) and their socks in `core` (tidy sock cells). -/
theorem rfChild_ret (lab data miss root co bt ar nw bat h d : Noun) (c : Cape) (a : Nat) (hf : TidyC c d)
    (hR : JugSets root) (hS : JugSets co) (hB : JugSets bt) (hA : JugSets ar)
    (hRc : JugElems CellN root) (hBc : JugElems CellN bt) (hT : JugElems TidyCell co) :
    ∃ x, nock (C (C (A 0) (C (A 0) (A a))) (C lab (C data (C (C miss (C root (C co (C bt (C ar nw))))) (C bat
      (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))))) rfChild = some x := by
  have hAx := rfAxT_run (A a) (C (A 0) (C (A 0) (A a))) lab data (C miss (C root (C co (C bt (C ar nw))))) bat
    (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) a
  rw [rfChild_eq]
  by_cases hax : 1 < a ∧ Hoon.capF a = 3
  rotate_left
  · rw [decide_eq_false hax] at hAx
    have hp : nock (C (A a) (C (C (A 0) (C (A 0) (A a))) (C lab (C data (C (C miss (C root (C co (C bt (C ar nw)))))
        (C bat (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana))))))) rfPrWeird =
        some (C miss (C root (C co (C bt (C ar nw))))) := by
      rw [rfPrWeird_eq]
      exact rf_print_some (by rf_ps) (by simp [nock_exec])
    simp [nock_exec, hAx, loob, hp]
  rw [decide_eq_true hax] at hAx
  have hBF := rfBattF_run (A a) (C (A 0) (C (A 0) (A a))) lab data (C miss (C root (C co (C bt (C ar nw))))) bat
    h (C root (C co (C bt (C ar nw)))) (Sock.mk c d)
  obtain ⟨cb, db, hb⟩ := pullLoop_mk 2 c d
  simp [So.pull, sock_toNoun_mk, hb] at hBF
  have hBT := rfBattT_run (Sock.mk cb db) (A a) (C (A 0) (C (A 0) (A a))) lab data
    (C miss (C root (C co (C bt (C ar nw))))) bat (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
  simp [sock_toNoun_mk] at hBT
  have hpr : ∀ t n, nock (C (C cb.toNoun db) (C (A a) (C (C (A 0) (C (A 0) (A a))) (C lab (C data
      (C (C miss (C root (C co (C bt (C ar nw))))) (C bat (C (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
        ana)))))))) (psF 65534 n t (C (A 0) (A 254))) = some (C miss (C root (C co (C bt (C ar nw))))) := by
    intro t n
    exact rf_print_some (by rf_ps) (by simp [nock_exec])
  cases hcb : Ca.all cb with
  | false =>
    rw [hcb] at hBT
    simp [nock_exec, hAx, loob, hBF, hBT, rfPrLostBatt_eq, hpr]
  | true =>
    rw [hcb] at hBT
    rcases db with k | ⟨b1, b2⟩
    · simp [nock_exec, hAx, loob, hBF, hBT, rfPrAtomBatt_eq, hpr]
    have hF := rfFore_run (C cb.toNoun (C b1 b2)) (C (A 0) (C (A 0) (A a))) lab data
      (C miss (C root (C co (C bt (C ar nw))))) bat h (C root (C co (C bt (C ar nw)))) a (Sock.mk c d)
    obtain ⟨cf, df, hfo⟩ := pullLoop_mk a c d
    have hft : TidyC cf df := by
      have := tidy_pullLoop a c d hf
      rwa [hfo] at this
    have ha0 : a ≠ 0 := by omega
    simp [So.pull, sock_toNoun_mk, hfo, ha0] at hF
    obtain ⟨l, hP, hm⟩ := rfPast_run (C cb.toNoun (C b1 b2)) (A a) (C (A 0) (C (A 0) (A a))) lab data miss root co
      bt (C ar nw) bat (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) df cf hR hB
    simp only [rfS7] at hP
    obtain ⟨x, hx⟩ := rfL1_ret cb.toNoun b1 b2 (C (A 0) (C (A 0) (A a))) lab data miss root co bt ar nw bat
      (C h (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) df cf a hax.1 hax.2 hft hR hS hB hA hT l
      (fun y hy => by
        rcases hm y hy with ⟨k, t, hg, hh⟩ | ⟨k, t, hg, hh⟩
        · exact hRc _ _ _ _ hg hh
        · exact hBc _ _ _ _ hg hh)
    exact ⟨x, by simp [nock_exec, hAx, loob, hBF, hBT, hF, hP, hx]⟩

set_option maxHeartbeats 4000000 in
/-- **`+register-fast` returns on tidy socks at registrations in `RegsGood`.** -/
theorem regFastRet : RegFastRet RegsGood := by
  intro h f r hr hh hf
  obtain ⟨root, co, bt, ar, nw, rfl, hR, hS, hB, hA, hRc, hBc, hT⟩ := hr
  unfold regFastRun
  rw [← rfBat_pill, congrArg (nock (C rfBat _)) rfBat_eq]
  rcases h with _ | ⟨hc, hd⟩
  · simp [nock_exec, Sock.toNoun, Tag.void, eqCode]
  rcases f with _ | ⟨c, d⟩
  · simp [nock_exec, Sock.toNoun, Tag.void, eqCode]
  have hAC := rfAllClue_run (C (A 1) (C root (C co (C bt (C ar nw))))) rfBat (Sock.mk c d).toNoun
    (C root (C co (C bt (C ar nw)))) hd hc
  simp only [sock_toNoun_mk] at hAC ⊢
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
    simp [nock_exec, eqCode, hAC, loob, rfPrLostClue_eq, hp]
  | true =>
    rw [hca] at hAC
    obtain ⟨b, hCT, hb⟩ := rfClueT_run (C (C (A 1) (C root (C co (C bt (C ar nw))))) (C rfBat (C (C (C hc.toNoun hd)
      (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana))) hd
    cases b with
    | false =>
      have hp := hpr (C hd (C (C (A 1) (C root (C co (C bt (C ar nw))))) (C rfBat (C (C (C hc.toNoun hd)
        (C (C c.toNoun d) (C root (C co (C bt (C ar nw)))))) ana)))) rfTrBadClue 3 4094 14 (by rf_ps)
        (by simp [nock_exec])
      simp [nock_exec, eqCode, hAC, loob, hCT, rfPrBadClue_eq, hp]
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
        simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, rfPrInsane_eq, hp]
      obtain ⟨pa, hPa, hpa⟩ := rfParent_run (A lab) name dad rest (C (A 1) (C root (C co (C bt (C ar nw)))))
        rfBat (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
      rcases hpa with rfl | rfl | ⟨p, rfl⟩
      · have hp := hpr (C (A 0) (C (A lab) (C (C name (C dad rest)) (C (C (A 1) (C root (C co (C bt (C ar nw)))))
          (C rfBat (C (C (C hc.toNoun (C name (C dad rest))) (C (C c.toNoun d) (C root (C co (C bt (C ar nw))))))
            ana)))))) rfTrParent 3 16382 62 (by rf_ps) (by simp [nock_exec])
        simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, hPa, rfPrParent_eq, hp]
      · obtain ⟨x, hx⟩ := rfRoot_ret (A lab) (C name (C dad rest)) (A 1) root co bt ar nw rfBat
          (C hc.toNoun (C name (C dad rest))) d c hf hR hS hB hA
        exact ⟨x, by simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, hPa, hx]⟩
      · obtain ⟨x, hx⟩ := rfChild_ret (A lab) (C name (C dad rest)) (A 1) root co bt ar nw rfBat
          (C hc.toNoun (C name (C dad rest))) d c p hf hR hS hB hA hRc hBc hT
        exact ⟨x, by simp [nock_exec, eqCode, hAC, loob, hCT, hL, hSn, hPa, hx]⟩

end Compiler
end Formalization
