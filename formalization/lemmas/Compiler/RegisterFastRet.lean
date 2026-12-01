import lemmas.Compiler.RegisterFastCut
import lemmas.Hoon.ScowUd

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
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon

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

end Compiler
end Formalization
