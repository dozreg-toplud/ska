import lemmas.Compiler.RegisterFastCut
import lemmas.Hoon.ScowUd
import lemmas.Compiler.Lib
import lemmas.Compiler.CapeSize
import lemmas.Compiler.PokeLinkJetsP
import lemmas.Hoon.TapIn
import lemmas.Hoon.IntIn
import lemmas.Compiler.PokeLinkRegTem
import lemmas.Ska.Bake

/-!
# The links of `+register-fast`'s return (track F, `RegFastRet`)

The parts of the gate that `RegFastRet RegsGood` needs to return, each on its own, on the cut
of `RegisterFastCut.lean` (`tools/gen/rfcut.py`).

* **`sf_run`**: `+safe` returns on every noun, `~` or `[~ nomm prod]` (`SfOut`).
* **`fp_run`**: `+fast-parent` returns on every noun, `~`, `[~ ~]` or `[~ ~ p]` (`FpOut`), in a
  context that holds `+safe` at its axis (`ana`, `ana_sfeArm`).
* **`sane_tas`**: `((sane %tas) b)` returns a flag on every atom `b` (`snaTas_run`: the loop over the
  bytes of `b`, by induction on `len - inx`), in a context that holds what it reads (`SaneIn`;
  `saneIn_layer4`).
* **`scot_ud`**: `+scot %ud` returns an atom: `rent` of the door `co` is `(rap 3 rend)`, `rend` is
  `scowUd` (`rend_ud`, a tape by `scowUd_tape`), `+rap` returns an atom on a tape (`rap_loop`).
* **`rfLabel_run`**: the label `name.clue` or `(cat 3 -.name.clue (scot %ud +.name.clue))` is an
  atom when the name is `@tas` or `[@tas @]` (`ClueName`); `rfLabel_ana` in `ana`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel

/-- What `+safe` returns: `~`, or `[~ nomm prod]`. -/
def SfOut (r : Noun) : Prop := r = A 0 ∨ ∃ n p, r = C (A 0) (C n p)

/-- **`+safe` returns on every noun** (its own battery on the sample `fol`, any context). -/
theorem sf_run (ctx fol : Noun) : ∃ r, nock (C sfeBat (C fol ctx)) sfeBat = some r ∧ SfOut r := by
  match fol with
  | .atom a =>
    refine ⟨A 0, ?_, Or.inl rfl⟩
    rw [congrArg (nock (C sfeBat _)) sfeBat_eq]
    simp [nock_exec]
  | .cell (.cell p1 p2) (.cell q1 q2) =>
    obtain ⟨r1, h1, o1⟩ := sf_run ctx (C p1 p2)
    obtain ⟨r2, h2, o2⟩ := sf_run ctx (C q1 q2)
    rw [congrArg (nock (C sfeBat _)) sfeBat_eq]
    rcases o1 with rfl | ⟨n1, x1, rfl⟩ <;> rcases o2 with rfl | ⟨n2, x2, rfl⟩ <;>
      simp [nock_exec, h1, h2, SfOut]
  | .cell (.cell p1 p2) (.atom b) =>
    refine ⟨A 0, ?_, Or.inl rfl⟩
    rw [congrArg (nock (C sfeBat _)) sfeBat_eq]
    simp [nock_exec, eqCode]
  | .cell (.atom a) q =>
    rw [congrArg (nock (C sfeBat _)) sfeBat_eq]
    by_cases h1 : a = 1
    · subst h1
      exact ⟨C (A 0) (C (C (A 1) q) q), by simp [nock_exec, eqCode], Or.inr ⟨_, _, rfl⟩⟩
    by_cases h11 : a = 11
    · subst h11
      match q with
      | .atom b =>
        refine ⟨A 0, ?_, Or.inl rfl⟩
        simp [nock_exec, eqCode]
      | .cell (.atom t) (.atom b) =>
        refine ⟨A 0, ?_, Or.inl rfl⟩
        simp [nock_exec, eqCode]
      | .cell (.atom t) (.cell p1 p2) =>
        obtain ⟨r1, e1, o1⟩ := sf_run ctx (C p1 p2)
        rcases o1 with rfl | ⟨n1, x1, rfl⟩ <;> simp [nock_exec, eqCode, e1, SfOut] <;>
          repeat (split <;> simp_all [nock_exec, eqCode])
      | .cell (.cell t h) (.atom b) =>
        refine ⟨A 0, ?_, Or.inl rfl⟩
        rcases t with t | ⟨t1, t2⟩ <;> rcases h with h | ⟨h1, h2⟩ <;> simp [nock_exec, eqCode]
      | .cell (.cell (.cell t1 t2) h) (.cell p1 p2) =>
        refine ⟨A 0, ?_, Or.inl rfl⟩
        simp [nock_exec, eqCode]
      | .cell (.cell (.atom t) (.atom h)) (.cell p1 p2) =>
        refine ⟨A 0, ?_, Or.inl rfl⟩
        simp [nock_exec, eqCode]
      | .cell (.cell (.atom t) (.cell h1 h2)) (.cell p1 p2) =>
        obtain ⟨r1, e1, o1⟩ := sf_run ctx (C h1 h2)
        obtain ⟨r2, e2, o2⟩ := sf_run ctx (C p1 p2)
        rcases o1 with rfl | ⟨n1, x1, rfl⟩ <;> rcases o2 with rfl | ⟨n2, x2, rfl⟩ <;>
          simp [nock_exec, eqCode, e1, e2, SfOut] <;> repeat (split <;> simp_all [nock_exec, eqCode])
    · refine ⟨A 0, ?_, Or.inl rfl⟩
      rcases q with b | ⟨q1, q2⟩ <;> simp [nock_exec, eqCode, h1, h11, Ne.symm h1, Ne.symm h11]
termination_by fol

/-- What `+fast-parent` returns: `~` (not a parent formula), `[~ ~]` (a root), `[~ ~ p]` (a
child at the axis `p`). -/
def FpOut (r : Noun) : Prop := r = A 0 ∨ r = C (A 0) (A 0) ∨ ∃ p, r = C (A 0) (C (A 0) (A p))

/-- **`+fast-parent` returns on every noun**, in a context that holds `+safe` at its axis. -/
theorem fp_run (ctx : Noun) (hc : slot? armtab.«s8/safe».cax ctx = some sfeArm) (fol : Noun) :
    ∃ r, nock (C fpBat (C fol ctx)) fpBat = some r ∧ FpOut r := by
  match fol with
  | .atom a =>
    refine ⟨A 0, ?_, Or.inl rfl⟩
    rw [congrArg (nock (C fpBat _)) fpBat_eq]
    simp [nock_exec]
  | .cell (.cell p1 p2) q =>
    refine ⟨A 0, ?_, Or.inl rfl⟩
    rw [congrArg (nock (C fpBat _)) fpBat_eq]
    simp [nock_exec, eqCode]
  | .cell (.atom a) q =>
    rw [congrArg (nock (C fpBat _)) fpBat_eq]
    by_cases h1 : a = 1
    · subst h1
      rcases q with b | ⟨q1, q2⟩
      · by_cases hb : b = 0
        · subst hb; exact ⟨_, by simp [nock_exec, eqCode], Or.inr (Or.inl rfl)⟩
        · exact ⟨A 0, by simp [nock_exec, eqCode, hb, Ne.symm hb], Or.inl rfl⟩
      · exact ⟨A 0, by simp [nock_exec, eqCode], Or.inl rfl⟩
    by_cases h0 : a = 0
    · subst h0
      rcases q with b | ⟨q1, q2⟩
      · exact ⟨_, by simp [nock_exec, eqCode], Or.inr (Or.inr ⟨b, rfl⟩)⟩
      · exact ⟨A 0, by simp [nock_exec, eqCode], Or.inl rfl⟩
    by_cases h11 : a = 11
    · subst h11
      match q with
      | .atom b =>
        exact ⟨A 0, by simp [nock_exec, eqCode], Or.inl rfl⟩
      | .cell (.atom t) (.atom b) =>
        exact ⟨A 0, by simp [nock_exec, eqCode], Or.inl rfl⟩
      | .cell (.atom t) (.cell p1 p2) =>
        obtain ⟨r1, e1, o1⟩ := fp_run ctx hc (C p1 p2)
        exact ⟨r1, by simp [nock_exec, eqCode, e1], o1⟩
      | .cell (.cell t h) (.atom b) =>
        refine ⟨A 0, ?_, Or.inl rfl⟩
        rcases t with t | ⟨t1, t2⟩ <;> rcases h with h | ⟨h1, h2⟩ <;> simp [nock_exec, eqCode]
      | .cell (.cell (.cell t1 t2) h) (.cell p1 p2) =>
        exact ⟨A 0, by simp [nock_exec, eqCode], Or.inl rfl⟩
      | .cell (.cell (.atom t) (.atom h)) (.cell p1 p2) =>
        exact ⟨A 0, by simp [nock_exec, eqCode], Or.inl rfl⟩
      | .cell (.cell (.atom t) (.cell h1 h2)) (.cell p1 p2) =>
        obtain ⟨s, es, -⟩ := sf_run ctx (C h1 h2)
        obtain ⟨r1, e1, o1⟩ := fp_run ctx hc (C p1 p2)
        have hs : nock ctx sfeArm = some (C sfeBat (C (C (A 0) (A 0)) ctx)) := by
          rw [sfeArm_eq]; simp [nock_exec]
        by_cases hz : s = A 0
        · subst hz
          exact ⟨A 0, by simp [nock_exec, eqCode, hc, hs, es], Or.inl rfl⟩
        · refine ⟨r1, ?_, o1⟩
          cases s with
          | atom k =>
            have hk : k ≠ 0 := fun e => hz (by rw [e])
            simp [nock_exec, eqCode, hc, hs, es, e1, hk, Ne.symm hk]
          | cell x y => simp [nock_exec, eqCode, hc, hs, es, e1]
    · refine ⟨A 0, ?_, Or.inl rfl⟩
      rcases q with b | ⟨q1, q2⟩ <;> simp [nock_exec, eqCode, h1, h0, h11, Ne.symm h1, Ne.symm h0, Ne.symm h11]
termination_by fol

/-- A flag: `&` or `|`. -/
def FlagN (x : Noun) : Prop := x = A 0 ∨ x = A 1

/-- What `+sane` reads of the core `c` it is an arm of (layer 4): the arms `end`, `met`, `cut`
of layer 2 (`slot? 7 c`) and `gte`, `lte` of layer 1 (`slot? 15 c`). -/
def SaneIn (c : Noun) : Prop :=
  (∃ l2, slot? 7 c = some l2 ∧ EndIn l2 ∧ MetIn l2 ∧ CutIn l2) ∧
  (∃ l1, slot? 15 c = some l1 ∧ GteIn l1 ∧ LteIn l1)

theorem saneIn_layer4 : SaneIn layer4 := by
  obtain ⟨ha, _, hm, hlt, hle, hge, _, _, _, _, hdi, hmd⟩ := arith_layer1
  have hl : Layers layer4 layer3 layer2 layer1 := ⟨layer4_layer3, layer3_layer2, layer2_layer1⟩
  have hbex : BexIn layer2 := ⟨bex.arm_at, hm⟩
  have hrsh : RshIn layer2 := ⟨rsh.arm_at, hbex, hdi⟩
  have hend : EndIn layer2 := ⟨end.arm_at, hbex, hmd⟩
  exact ⟨⟨layer2, hl.l2, hend, ⟨met.arm_at, hrsh⟩, ⟨cut.arm_at, hend, hrsh⟩⟩, ⟨layer1, hl.l1, hge, hle⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The loop of `%tas`** returns a flag from `inx ≤ len`, by induction on `len - inx`. -/
theorem snaTas_run {c : Noun} (hc : SaneIn c) (a b len : Nat) :
    ∀ k inx, len - inx = k → inx ≤ len → ∃ x,
      nock (C snaTas (C (C (A inx) (A len)) (C snaIn (C (A b) (C snaBat (C (A a) c)))))) snaTas = some x ∧
        FlagN x := by
  obtain ⟨⟨l2, h7, hend, hmet, hcut⟩, ⟨l1, h15, hge, hle⟩⟩ := hc
  intro k
  induction k with
  | zero =>
    intro inx hk hi
    have e : inx = len := by omega
    subst e
    refine ⟨A 0, ?_, Or.inl rfl⟩
    rw [congrArg (nock (C snaTas _)) snaTas_eq]
    simp [nock_exec, eqCode]
  | succ k ih =>
    intro inx hk hi
    obtain ⟨x, e1, o1⟩ := ih (inx + 1) (by omega) (by omega)
    have hne : inx ≠ len := by omega
    have hc1 := hcut.1
    have hg1 := hge.1
    have hl1 := hle.1
    have hcg := cut_gate l2 hcut.2
    have hgg := gte_gate l1 hge.2
    have hlg := lte_gate l1 hle.2
    rw [congrArg (nock (C snaTas _)) snaTas_eq]
    rcases o1 with rfl | rfl <;>
      simp [nock_exec, eqCode, hne, h7, h15, hc1, hg1, hl1, hcg, hgg, hlg, e1, loob, FlagN] <;>
      repeat (split <;> try simp [nock_exec, eqCode, h7, h15, hc1, hg1, hl1, hcg, hgg, hlg, e1, loob, FlagN])

/-- **`((sane %tas) b)` returns a flag** on every atom `b`, in a context that holds what it
reads. -/
theorem sane_tas {c : Noun} (hc : SaneIn c) (b : Nat) :
    ∃ x, nock (C snaIn (C (A b) (C snaBat (C (A 0x736174) c)))) snaIn = some x ∧ FlagN x := by
  obtain ⟨x, e1, o1⟩ := snaTas_run hc 0x736174 b (metF 3 b) (metF 3 b) 0 rfl (Nat.zero_le _)
  obtain ⟨⟨l2, h7, hend, hmet, hcut⟩, -⟩ := hc
  refine ⟨x, ?_, o1⟩
  rw [congrArg (nock (C snaIn _)) snaIn_eq]
  have he := end_gate l2 hend (A 3) 3 1 0x736174 (Or.inr ⟨rfl, rfl⟩)
  simp [nock_exec, eqCode, snaEnd_eq, snaMet_eq, h7, hend.1, hmet.1, he, met_gate l2 hmet.2, e1]

/-! ## The label: `+scot %ud` -/

theorem scot_arm (c : Noun) : nock c scotArm = some (C scotBat (C (C (A 0) (A 0)) c)) := by
  rw [scotArm_eq]; simp [nock_exec]

/-- **`+scot %ud` returns an atom**, `(rap 3 (scow %ud m))` (`rap_loop` on the tape of `scow_ud`),
in a core `l4` that holds what `+scow %ud` reads (`ScowIn`) and `+rap`, `+cat` in its layer 2. -/
theorem scot_ud {l4 l3 l2 l1 : Noun} (h : ScowIn l4 l3 l2 l1)
    (hr : slot? armtab.«s15/rap».cax l2 = some armtab.«s15/rap».arm) (hc : CatIn l2) (m : Nat) :
    ∃ v, nock (C scotBat (C (C (A 0x6475) (A m)) l4)) scotBat = some (A v) := by
  obtain ⟨r, hr', ht⟩ := scowUd_tape m
  obtain ⟨l, rfl⟩ := tape_of_isTape _ ht
  obtain ⟨v, hv⟩ := rap_loop l2 hc 3 _ (isTape_tape l)
  refine ⟨v, ?_⟩
  have hco := h.co
  have hd := rend_ud h m
  rw [hr'] at hd
  simp only [armtab.«s13/co».cax] at hco
  simp only [coDoor] at hd
  have hl2 := h.layers.l2
  have hra : ∀ x, nock x armtab.«s15/rap».arm = some (C rapBat (C (C (A 0) (A 0)) x)) := fun x => by
    rw [rap_arm_eq]; simp [nock_exec]
  rw [congrArg (nock (C scotBat _)) scotBat_eq]
  simp [nock_exec, hco, coArm, hl2, hr, hra, hd, hv]

/-- The `name` of a clue: `@tas`, or `[@tas @]` (`?=([name=$@(@tas [@tas @]) dad=^ *] clue)`). -/
def ClueName (n : Noun) : Prop := (∃ a, n = A a) ∨ ∃ p q, n = C (A p) (A q)

/-- **The label is an atom**: `name.clue`, or `(cat 3 -.name.clue (scot %ud +.name.clue))`, on
the subject `[data gen gate]` of the gate's battery, its context `ctx` holding layer 4 (with
`+scot` and what `+scow %ud` reads) and layer 2 (`+rap`, `+cat`). -/
theorem rfLabel_run {ctx l4 l3 l2 l1 : Noun} (h4 : slot? 2047 ctx = some l4) (h : ScowIn l4 l3 l2 l1)
    (hs : slot? armtab.«s13/scot».cax l4 = some scotArm)
    (hr : slot? armtab.«s15/rap».cax l2 = some armtab.«s15/rap».arm) (hc : CatIn l2)
    (name rest gen bat sam : Noun) (hn : ClueName name) :
    ∃ x, nock (C (C name rest) (C gen (C bat (C sam ctx)))) rfLabel = some (A x) := by
  rcases hn with ⟨a, rfl⟩ | ⟨p, q, rfl⟩
  · exact ⟨a, by rw [rfLabel_eq]; simp [nock_exec]⟩
  · have h2 : slot? 8191 ctx = some l2 := by
      simpa using slot_tail_of (slot_tail_of h4 h.layers.1) h.layers.2.1
    obtain ⟨v, e⟩ := scot_ud h hr hc q
    refine ⟨v * 2 ^ (2 ^ 3 * metF 3 p) + p, ?_⟩
    rw [rfLabel_eq]
    simp only [armtab.«s13/scot».cax] at hs
    simp [nock_exec, h4, h2, hs, scot_arm, e, hc.1, cat_gate l2 hc.2 3 p v]

/-- The pill's `ana` holds what the label reads. -/
theorem rfLabel_ana (name rest gen bat sam : Noun) (hn : ClueName name) :
    ∃ x, nock (C (C name rest) (C gen (C bat (C sam ana)))) rfLabel = some (A x) :=
  rfLabel_run ana_layer4 scowIn_layer4 scot_at (by kernel_rfl) mugNeeds_layer2.2.2.2 name rest gen bat sam hn

/-! ## The calls of the gate, each on the subject where the gate runs it

The gate's core is `[bat [clue prod reg] ana]`; the battery pushes `gen`, `data.clue`, the label,
the parent; the child registration pushes the parent's axis `p`, `batt`, `fore`, and the loops
`past` (with their batteries) and `pax`, `socks`. -/

/-- **`(all:ca cape.clue)`**: `+ca` and its `all` from the library core in `ana`. -/
theorem rfAllClue_run (gen bat f r d : Noun) (c : Cape) :
    nock (C gen (C bat (C (C (C c.toNoun d) (C f r)) ana))) rfAllClue = some (loob (Ca.all c)) := by
  rw [rfAllClue_eq]
  simp [nock_exec, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm,
    ca_all_gate]

/-- **`((sane %tas) label)` returns a flag**: `+sane` of layer 4 in `ana`. -/
theorem rfSane_run (lab : Nat) (data gen bat sam : Noun) :
    ∃ x, nock (C (A lab) (C data (C gen (C bat (C sam ana))))) rfSane = some x ∧ FlagN x := by
  obtain ⟨x, e, hx⟩ := sane_tas saneIn_layer4 lab
  refine ⟨x, ?_, hx⟩
  have hs := sane_at
  simp only [armtab.«s13/sane».cax] at hs
  have hb : nock (C snaBat (C (A 0x736174) layer4)) snaBat =
      some (C snaIn (C (A 0) (C snaBat (C (A 0x736174) layer4)))) := by
    rw [congrArg (nock (C snaBat _)) snaBat_eq]; simp [nock_exec]
  rw [rfSane_eq]
  simp [nock_exec, ana_layer4, hs, snaArm_eq, hb, e]

/-- **`(fast-parent dad.clue)` returns** `~`, `[~ ~]` or `[~ ~ p]`: `+fast-parent` of `ana`. -/
theorem rfParent_run (lab name dad rest gen bat sam : Noun) :
    ∃ x, nock (C lab (C (C name (C dad rest)) (C gen (C bat (C sam ana))))) rfParent = some x ∧
      FpOut x := by
  obtain ⟨x, e, hx⟩ := fp_run ana ana_sfeArm dad
  refine ⟨x, ?_, hx⟩
  have hf := ana_fpArm
  simp only [armtab.«s8/fast-parent».cax] at hf
  rw [rfParent_eq]
  simp [nock_exec, hf, fpArm_eq, e]

/-- **`&((gth axis 1) =(3 (cap axis)))`**: `+gth`, `+cap` of layer 1 in `ana`; `+cap` runs only
past `+gth`, so on `p ≥ 2`. -/
theorem rfAxT_run (p par lab data gen bat sam : Noun) (a : Nat) :
    nock (C (A a) (C par (C lab (C data (C gen (C bat (C sam ana))))))) rfAxT =
      some (loob (decide (1 < a ∧ Hoon.capF a = 3))) := by
  obtain ⟨-, -, -, -, -, -, hgt, -, -, -, hdv, -⟩ := arith_layer1
  have h1 := ana_layer1
  simp only [capeSize.layer1.axis] at h1
  rw [rfAxT_eq]
  by_cases ha : 1 < a
  · have hc := cap_gate layer1 hdv a ha
    by_cases h3 : Hoon.capF a = 3
    · simp [nock_exec, h1, hgt.1, gth_arm, gth_gate layer1 hgt.2, cap.arm_at, cap_arm, hc, ha, h3, loob]
    · have h3' : ¬ (3 = Hoon.capF a) := fun e => h3 e.symm
      simp [nock_exec, h1, hgt.1, gth_arm, gth_gate layer1 hgt.2, cap.arm_at, cap_arm, hc, ha, h3, h3',
        loob]
  · simp [nock_exec, h1, hgt.1, gth_arm, gth_gate layer1 hgt.2, ha, loob]

/-- **`(pull:so prod 2)`**: `+so` and its `pull` from the library core in `ana`. -/
theorem rfBattF_run (p par lab data gen bat h r : Noun) (f : Sock) :
    nock (C p (C par (C lab (C data (C gen (C bat (C (C h (C f.toNoun r)) ana))))))) rfBattF =
      (So.pull f 2).map Sock.toNoun := by
  rw [rfBattF_eq]
  simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm,
    so_pull_pill]

/-- **`&(?=(^ batt) (all:ca cape.batt))`**. -/
theorem rfBattT_run (b : Sock) (p par lab data gen bat sam : Noun) :
    nock (C b.toNoun (C p (C par (C lab (C data (C gen (C bat (C sam ana)))))))) rfBattT =
      some (loob (match b with | .void => false | .mk c _ => Ca.all c)) := by
  rw [rfBattT_eq]
  rcases b with _ | ⟨c, d⟩
  · simp [nock_exec, Sock.toNoun, loob]
  · cases hc : Ca.all c <;>
      simp [nock_exec, Sock.toNoun, knit_anno.lib.arm_at, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at,
        ca_all_arm, ca_all_gate, hc, loob]

/-- **`(pull:so prod axis)`**. -/
theorem rfFore_run (b par lab data gen bat h r : Noun) (a : Nat) (f : Sock) :
    nock (C b (C (A a) (C par (C lab (C data (C gen (C bat (C (C h (C f.toNoun r)) ana)))))))) rfFore =
      (So.pull f a).map Sock.toNoun := by
  rw [rfFore_eq]
  simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm,
    so_pull_pill]

/-- The subject of the sock loop: its battery `l2`, `socks`, `pax`, the battery `l1` of the past
loop, `past`, `fore`, `batt`, the parent's axis, the parent, the label, `data.clue`, `gen`, the
gate's core. -/
abbrev rfT2 (l2 socks pax l1 past fore batt p par lab data gen bat sam : Noun) : Noun :=
  C l2 (C socks (C pax (C l1 (C past (C fore (C batt (C p (C par (C lab (C data (C gen
    (C bat (C sam ana)))))))))))))

/-- **`(huge:so i.socks fore)`**. -/
theorem rfHuge_run (l2 st pax l1 past batt p par lab data gen bat sam : Noun) (s fore : Sock) :
    nock (rfT2 l2 (C s.toNoun st) pax l1 past fore.toNoun batt p par lab data gen bat sam) rfHuge =
      (So.huge s fore).map loob := by
  rw [rfHuge_eq]
  simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
    so_huge_gate]

/-- **`(darn:so [[& |] data.batt ~] axis i.socks)`**. -/
theorem rfDarn_run (l2 st pax l1 past fore cb db par lab data gen bat sam : Noun) (a : Nat)
    (s : Sock) :
    nock (rfT2 l2 (C s.toNoun st) pax l1 past fore (C cb db) (A a) par lab data gen bat sam) rfDarn =
      (So.darn (.mk (.cell .yes .no) (C db (A 0))) a s).map Sock.toNoun := by
  rw [rfDarn_eq]
  have e := so_darn_pill (.mk (.cell .yes .no) (C db (A 0))) a s
  simp only [sock_toNoun_mk, Cape.toNoun] at e
  simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.darn.arm_at, so_darn_arm, e]

/-- **`?=([name=$@(@tas [@tas @]) dad=^ *] clue)`** on `data.clue`: a flag, and when it is `&`
the data is `[name dad rest]` with a `ClueName` and a cell `dad`. -/
theorem rfClueT_run (S data : Noun) :
    ∃ b : Bool, nock (C data S) rfClueT = some (loob b) ∧
      (b = true → ∃ name dad rest, data = C name (C dad rest) ∧ ClueName name ∧ CellN dad) := by
  rw [rfClueT_eq]
  rcases data with a | ⟨nm, t | ⟨d | ⟨d1, d2⟩, rest⟩⟩
  · exact ⟨false, by simp [nock_exec, loob], by simp⟩
  · refine ⟨false, ?_, by simp⟩
    rcases nm with _ | ⟨_ | _, _ | _⟩ <;> simp [nock_exec, loob]
  · refine ⟨false, ?_, by simp⟩
    rcases nm with _ | ⟨_ | _, _ | _⟩ <;> simp [nock_exec, loob]
  rcases nm with x | ⟨x | ⟨_, _⟩, y | ⟨_, _⟩⟩
  · exact ⟨true, by simp [nock_exec, loob], fun _ => ⟨_, _, _, rfl, Or.inl ⟨x, rfl⟩, ⟨_, _, rfl⟩⟩⟩
  · exact ⟨true, by simp [nock_exec, loob], fun _ => ⟨_, _, _, rfl, Or.inr ⟨x, y, rfl⟩, ⟨_, _, rfl⟩⟩⟩
  all_goals exact ⟨false, by simp [nock_exec, loob], by simp⟩

/-- The pill's layer 2 holds `+by`, `+in`, `+ju` and what they read. -/
theorem rfJuIn : JuIn mugF layer2 :=
  ⟨by.arm_at, in.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

/-- `~(tap in s)` of the pill on a set. -/
theorem rfTap (s : Noun) (hs : IsSet mugF s) :
    nock (C in.battery (C s layer2)) by.tap.arm = some (listN (tapList s)) := by
  rw [tap_arm, tap_loop, show A 0 = listN [] from rfl, tapF_list (Tree.of_isSet hs), List.append_nil]

/-- `~(get ju a)` of the pill on a key: a set (`~` when the key is absent). -/
theorem rfJuGet (a k : Noun) (h : JugSets a) :
    ∃ s, nock (C ju.get.battery (C k (C ju.battery (C a layer2)))) ju.get.battery = some s ∧
      IsSet mugF s ∧ ∀ x, Has s x → ∃ t, Get a k t ∧ Has t x := by
  obtain ⟨hg1, hg2⟩ := ju_get layer2 rfJuIn a k h.1
  by_cases hx : ∃ s, Get a k s
  · obtain ⟨s, hs⟩ := hx
    exact ⟨s, nock_of_eval (hg1 s hs), h.2 _ _ hs, fun x hx => ⟨s, hs, hx⟩⟩
  · exact ⟨A 0, nock_of_eval (hg2 fun s hs => hx ⟨s, hs⟩), isSet_nil,
      fun x hx => absurd hx not_has_atom⟩

/-- **`socks`: `~(tap in (~(get ju core.gen) i.past))`**, on the subject `[pax past-loop]`: a list of
the elements of the set of `core` under `i.past` (empty when there is none). -/
theorem rfSocks_run (pax l1 pt past fore batt p par lab data miss root co rest bat sam : Noun)
    (hS : JugSets co) :
    ∃ l, nock (C pax (C l1 (C (C pt past) (C fore (C batt (C p (C par (C lab (C data
      (C (C miss (C root (C co rest))) (C bat (C sam ana)))))))))))) rfSocks = some (listN l) ∧
      ∀ x ∈ l, ∃ s, Get co pt s ∧ Has s x := by
  have h2 := ana_layer2
  simp only [gitG.layer2.axis] at h2
  obtain ⟨s, hju, hset, hmem⟩ := rfJuGet co pt hS
  refine ⟨tapList s, ?_, fun x hx => hmem x ((mem_tapList_set hset x).1 hx)⟩
  rw [rfSocks_eq]
  simp [nock_exec, h2, in.arm_at, in_arm, in.tap.arm_at, rfTap s hset, ju.arm_at, ju_arm,
    ju.get.arm_at, ju_get_arm, hju]

/-- The subject of `past`: `fore`, `batt`, the parent's axis, the parent, the label, `data.clue`,
`gen` with the registrations `[root core batt ..]`, the gate's core. -/
abbrev rfS7 (fore batt p par lab data miss root co bt rest bat sam : Noun) : Noun :=
  C fore (C batt (C p (C par (C lab (C data (C (C miss (C root (C co (C bt rest)))) (C bat (C sam ana))))))))

/-- **The parents in `root`**: `?.  (~(has by root.gen) data.fore)  ~  ?.  (all:ca cape.fore)  ~
(~(get ju root.gen) data.fore)`, a set of elements of `root`. -/
theorem rfPastA_run (batt p par lab data miss root co bt rest bat sam df : Noun) (cf : Cape)
    (hR : JugSets root) :
    ∃ s, nock (rfS7 (C cf.toNoun df) batt p par lab data miss root co bt rest bat sam) rfPastA = some s ∧
      IsSet mugF s ∧ ∀ x, Has s x → ∃ k t, Get root k t ∧ Has t x := by
  have h2 := ana_layer2
  simp only [gitG.layer2.axis] at h2
  obtain ⟨f, hf, hfi⟩ := has_by_pill root df hR.1
  have hh := nock_of_eval hf
  rw [rfPastA_eq]
  cases f with
  | false =>
    exact ⟨A 0, by simp [nock_exec, h2, by.arm_at, by_arm, by.has.arm_at, has_arm, hh, loob], isSet_nil,
      fun x hx => absurd hx not_has_atom⟩
  | true =>
    obtain ⟨s, hju, hset, hmem⟩ := rfJuGet root df hR
    cases hc : Ca.all cf
    · exact ⟨A 0, by
        simp [nock_exec, h2, by.arm_at, by_arm, by.has.arm_at, has_arm, hh, loob, knit_anno.lib.arm_at,
          ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, ca_all_gate, hc], isSet_nil,
        fun x hx => absurd hx not_has_atom⟩
    · exact ⟨s, by
        simp [nock_exec, h2, by.arm_at, by_arm, by.has.arm_at, has_arm, hh, loob, knit_anno.lib.arm_at,
          ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, ca_all_gate, hc, ju.arm_at, ju_arm,
          ju.get.arm_at, ju_get_arm, hju], hset, fun x hx => ⟨df, hmem x hx⟩⟩

/-- **The parents in `batt`**: `(~(get ju batt.gen) data.batt-fore)` of `batt-fore=(pull:so fore 2)`
when it is a known cell, else `~`; a set of elements of `batt`. -/
theorem rfPastB_run (batt p par lab data miss root co bt rest bat sam df : Noun) (cf : Cape)
    (hB : JugSets bt) :
    ∃ s, nock (rfS7 (C cf.toNoun df) batt p par lab data miss root co bt rest bat sam) rfPastB = some s ∧
      IsSet mugF s ∧ ∀ x, Has s x → ∃ k t, Get bt k t ∧ Has t x := by
  have h2 := ana_layer2
  simp only [gitG.layer2.axis] at h2
  have hp := so_pull_pill (Sock.mk cf df) 2
  simp only [So.pull, sock_toNoun_mk] at hp
  rw [rfPastB_eq]
  rcases hq : So.pullLoop cf df 2 with _ | ⟨cb, db⟩
  · rw [hq] at hp
    exact ⟨A 0, by simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.pull.arm_at,
      so_pull_arm, hp, Sock.toNoun], isSet_nil, fun x hx => absurd hx not_has_atom⟩
  rw [hq] at hp
  cases hc : Ca.all cb
  · exact ⟨A 0, by simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.pull.arm_at,
      so_pull_arm, hp, Sock.toNoun, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, ca_all_gate, hc,
      loob], isSet_nil, fun x hx => absurd hx not_has_atom⟩
  rcases db with k | ⟨d1, d2⟩
  · exact ⟨A 0, by simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.pull.arm_at,
      so_pull_arm, hp, Sock.toNoun, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, ca_all_gate, hc,
      loob], isSet_nil, fun x hx => absurd hx not_has_atom⟩
  obtain ⟨s, hju, hset, hmem⟩ := rfJuGet bt (C d1 d2) hB
  exact ⟨s, by simp [nock_exec, h2, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.pull.arm_at,
    so_pull_arm, hp, Sock.toNoun, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, ca_all_gate, hc,
    loob, ju.arm_at, ju_arm, ju.get.arm_at, ju_get_arm, hju], hset, fun x hx => ⟨_, hmem x hx⟩⟩

/-- **`past`: `~(tap in (~(uni in A) B))`** of the two sets: a list of elements of `root` and
`batt`. -/
theorem rfPast_run (batt p par lab data miss root co bt rest bat sam df : Noun) (cf : Cape)
    (hR : JugSets root) (hB : JugSets bt) :
    ∃ l, nock (rfS7 (C cf.toNoun df) batt p par lab data miss root co bt rest bat sam) rfPast =
      some (listN l) ∧
      ∀ x ∈ l, (∃ k t, Get root k t ∧ Has t x) ∨ ∃ k t, Get bt k t ∧ Has t x := by
  have h2 := ana_layer2
  simp only [gitG.layer2.axis] at h2
  obtain ⟨sA, eA, hA, mA⟩ := rfPastA_run batt p par lab data miss root co bt rest bat sam df cf hR
  obtain ⟨sB, eB, hB', mB⟩ := rfPastB_run batt p par lab data miss root co bt rest bat sam df cf hB
  obtain ⟨out, eu, ho, hm⟩ := uni_in layer2 gorIn_morIn_layer2 sA sB hA hB'
  simp only [rfS7] at eA eB
  refine ⟨tapList out, ?_, fun x hx => ((hm x).1 ((mem_tapList_set ho x).1 hx)).imp (mA x) (mB x)⟩
  rw [rfPast_eq]
  simp [nock_exec, h2, in.arm_at, in_arm, in.tap.arm_at, rfTap out ho, in.uni.arm_at, uni_in_arm, eA, eB,
    eu]

/-! ## `+register-template` returns: the normalize trap -/

/-- **The normalize trap of `+register-template` is `normCD`** (the model of `+norm-sock`, the
same code), a crash where a cell of the cape lies over an atom: induction on the cape, the two
recursive calls on the halves. -/
theorem rtNormBat_run (X : Noun) : ∀ (c : Cape) (d : Noun),
    nock (C rtNormBat (C (C c.toNoun d) X)) rtNormBat = (Bake.normCD c d).map fun p => C p.1.toNoun p.2
  | Cape.yes, d => by
    rw [congrArg (nock (C rtNormBat _)) rtNormBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.no, d => by
    rw [congrArg (nock (C rtNormBat _)) rtNormBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.cell c1 c2, Noun.atom a => by
    rw [congrArg (nock (C rtNormBat _)) rtNormBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.cell c1 c2, Noun.cell d1 d2 => by
    have e1 := rtNormBat_run X c1 d1
    have e2 := rtNormBat_run X c2 d2
    rw [congrArg (nock (C rtNormBat _)) rtNormBat_eq]
    rcases h1 : Bake.normCD c1 d1 with _ | ⟨cl, dl⟩
    · rw [h1] at e1
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, h1]
    rcases h2 : Bake.normCD c2 d2 with _ | ⟨cr, dr⟩
    · rw [h1] at e1; rw [h2] at e2
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, e2, h1, h2]
    rw [h1] at e1; rw [h2] at e2
    rcases cl with _ | _ | ⟨_, _⟩ <;> rcases cr with _ | _ | ⟨_, _⟩ <;>
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, e2, h1, h2]

/-- **The normalize step of `+register-template`**, in `ana`. -/
theorem rtNorm_run (B pax clue reg d : Noun) (c : Cape) :
    nock (C B (C (C pax (C (C c.toNoun d) (C clue reg))) ana)) rtNorm =
      (Bake.normCD c d).map fun p => C p.1.toNoun p.2 := by
  rw [rtNorm_eq]
  simp only [nock_exec]
  exact rtNormBat_run _ c d

end Compiler
end Formalization
