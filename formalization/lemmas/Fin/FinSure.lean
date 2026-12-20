import lemmas.Fin.FinCoSim

/-! # Toward `CoerceSim`: what the ops of `sure-loop` do (track FIN, run five, 2026-12-20)

Step (B1) of the plan of the report, section 24.1: the ops that `sure-loop` of `+coerce-sure` (Hoon line 6822)
puts in front of a block that is no soft label fill the need of the entry from the registers of the input need,
in the form that takes a `%lax` part in parts exactly where `+lax-parts` (Hoon 6857) is taken.

The fact that makes `+lax-parts` sound is (LAXFLAT), `laxFlat`: below a `%lax` of the need of an entry there is
no cell, only `%lax`, `%this`, `%none`.  It is a hypothesis here (executed: harness part 14, rows `vLaxFlat*`);
without it `fillNeed` in parts falls back to the whole noun where the ops crash (report, section 24.2).
Imported by no top. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. (LAXFLAT) and the form -/

/-- A need with no cell: `%none`, `%this`, and `%lax` of such. -/
def flatN : Need → Bool
  | Need.none => true
  | Need.this _ => true
  | Need.lax _ _ h t => flatN h && flatN t
  | _ => false

/-- **(LAXFLAT)**: below a `%lax` there is no cell. -/
def laxFlat : Need → Bool
  | Need.lax _ _ h t => flatN h && flatN t
  | Need.pair p q => laxFlat p && laxFlat q
  | Need.both _ h t => laxFlat h && laxFlat t
  | _ => true

theorem flatN_fits : ∀ (n : Need) (v : Noun), flatN n = true → fits n v = true
  | Need.none, v, _ => by cases v <;> rfl
  | Need.this _, v, _ => by cases v <;> rfl
  | Need.lax _ _ _ _, v, _ => by cases v <;> rfl
  | Need.pair _ _, _, h => by simp [flatN] at h
  | Need.both _ _ _, _, h => by simp [flatN] at h

theorem flatN_laxFlat : ∀ (n : Need), flatN n = true → laxFlat n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.lax _ _ _ _, h => by simpa [flatN, laxFlat] using h
  | Need.pair _ _, h => by simp [flatN] at h
  | Need.both _ _ _, h => by simp [flatN] at h

/-- The form `f` takes every `%lax` part of `n` whole, with 0 in the registers of the parts. -/
def WholeOn (f : Form) (n : Need) : Prop := ∀ y ∈ flattenNeed n, f.isWhole y = true ∧ f.rest y = A 0

theorem WholeOn.fill {f : Form} {n : Need} (h : WholeOn f n) (v : Noun) (m : Regs) :
    fillNeed f n v m = fillNeed whole n v m :=
  fillNeed_congr f whole n v m (fun y hy => ⟨(h y hy).1, (h y hy).2⟩)

/-- **The form of an entry**: against the input need `nd`, a `%lax` part of the need `tgt` of the entry is taken
in parts exactly where `sure-loop` takes `+lax-parts` (the input need is a cell there), and whole elsewhere. -/
def FormFor (f : Form) : Need → Need → Prop
  | Need.pair p q, Need.lax g r th tt => f.isWhole g = false ∧ f.rest r = A 0 ∧ FormFor f p th ∧ FormFor f q tt
  | Need.pair p q, Need.pair tp tq => FormFor f p tp ∧ FormFor f q tq
  | Need.both _ h t, Need.pair tp tq => FormFor f h tp ∧ FormFor f t tq
  | Need.both _ h t, Need.both _ th tt => FormFor f h th ∧ FormFor f t tt
  | _, tgt => WholeOn f tgt

/-! ## 2. Ops that do what a step on stores does, on stores that meet a premise -/

/-- The ops `K` do `F` on a store that meets `pre`: a crash with the trace where `F` gives none, and otherwise
the store that `F` gives, up to registers at or above `B`. -/
def SDo (B : Nat) (K : List Pole) (pre : Regs → Prop) (F : Regs → Option Regs) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs), pre m →
    match F m with
    | none => ∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st)
    | some m2 => ∃ m3, runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) ∧ Agree B m2 m3

theorem SDo.nil (B : Nat) (pre : Regs → Prop) : SDo B [] pre some := by
  intro σ O scry st tr m _
  exact ⟨m, rfl, Agree.refl _ _⟩

theorem SDo.congr {B : Nat} {K : List Pole} {pre : Regs → Prop} {F F' : Regs → Option Regs} (h : SDo B K pre F)
    (e : ∀ m, pre m → F m = F' m) : SDo B K pre F' := by
  intro σ O scry st tr m hp
  have a := h σ O scry st tr m hp
  rw [e m hp] at a
  exact a

theorem SDo.weaken {B B' : Nat} {K : List Pole} {pre pre' : Regs → Prop} {F : Regs → Option Regs}
    (h : SDo B K pre F) (hB : B' ≤ B) (hp : ∀ m, pre' m → pre m) : SDo B' K pre' F := by
  intro σ O scry st tr m hm
  have a := h σ O scry st tr m (hp m hm)
  cases e : F m with
  | none => rw [e] at a; exact a
  | some m2 =>
    rw [e] at a
    obtain ⟨m3, h3, hA⟩ := a
    exact ⟨m3, h3, hA.le hB⟩

/-- No store meets the premise. -/
theorem SDo.absurd {B : Nat} {K : List Pole} {pre : Regs → Prop} {F : Regs → Option Regs}
    (h : ∀ m, ¬ pre m) : SDo B K pre F := fun σ O scry st tr m hp => (h m hp).elim

/-- **Two lists of ops in a row**: the ops put later (`K2`) run first. -/
theorem SDo.seq {B : Nat} {K1 K2 : List Pole} {pre1 pre2 : Regs → Prop} {F1 F2 : Regs → Option Regs}
    (h2 : SDo B K2 pre2 F2) (h1 : SDo B K1 pre1 F1)
    (hkeep : ∀ m m2 m3, pre2 m → pre1 m → F2 m = some m2 → Agree B m2 m3 → pre1 m3)
    (hagree : ∀ m m', Agree B m m' → FRel B (F1 m) (F1 m')) :
    SDo B (K2 ++ K1) (fun m => pre2 m ∧ pre1 m) (fun m => (F2 m).bind F1) := by
  intro σ O scry st tr m hp
  have a := h2 σ O scry st tr m hp.1
  dsimp only
  rw [runOps_append]
  cases e2 : F2 m with
  | none =>
    rw [e2] at a
    obtain ⟨m3, hk⟩ := a
    exact ⟨m3, by rw [hk]; rfl⟩
  | some m2 =>
    rw [e2] at a
    obtain ⟨m3, hk, hA⟩ := a
    rw [hk]
    have b := h1 σ O scry st tr m3 (hkeep m m2 m3 hp.1 hp.2 e2 hA)
    have hr := hagree m2 m3 hA
    simp only [Option.bind_some]
    cases e1 : F1 m2 with
    | none =>
      rw [e1] at hr
      rw [FRel.none_left hr] at b
      exact b
    | some m4 =>
      rw [e1] at hr
      obtain ⟨m4', e4, hA4⟩ := hr.some_left
      rw [e4] at b
      obtain ⟨m5, h5, hA5⟩ := b
      exact ⟨m5, h5, hA4.trans hA5⟩

/-- Ops that fill a need from the noun in a register (`KDo`), as ops on stores where the register holds it. -/
theorem SDo.ofKDo {B r : Nat} {K : List Pole} {n : Need} (h : KDo B r K n) (w : Noun) :
    SDo B K (fun m => read r m = some w) (fillNeed whole n w) :=
  fun σ O scry st tr m hp => h σ O scry st tr m w hp

/-- `[%mov r d]` on a store where `r` holds `v`. -/
theorem SDo.mov (B r d : Nat) (v : Noun) :
    SDo B [Pole.mov r d] (fun m => read r m = some v) (fun m => some (HoonMap.put m d (some v))) := by
  intro σ O scry st tr m hp
  exact ⟨_, by rw [runOps_mov O scry st tr r d [] m v hp]; rfl, Agree.refl _ _⟩

/-- The ops of `+lax-parts`. -/
theorem SDo.laxParts (B g r : Nat) :
    SDo B (laxPartsOps g r) (fun _ => True)
      (fun m => some (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0)))) := by
  intro σ O scry st tr m _
  exact ⟨_, by simp [laxPartsOps, runOps, execPole, localPole, store], Agree.refl _ _⟩

/-! ## 3. The premise of `sure-loop` on the store -/

/-- `.up` holds a noun whose part at the axis is the noun `v`. -/
def UpOK (up : Option (Nat × Nat × Nat)) (v : Noun) (m : Regs) : Prop :=
  ∀ u, up = some u → ∃ w, read u.1 m = some w ∧ slot? u.2.1 w = some v

/-- A fill of registers apart from those of the input need and of `.up` keeps the premise, up to registers at
or above `B`. -/
theorem pre_keep {f : Form} {nd n : Need} {up : Option (Nat × Nat × Nat)} {v w : Noun} {B : Nat} {m m2 m3 : Regs}
    (hpre : Holds nd v m ∧ UpOK up v m) (hf : fillNeed f n w m = some m2) (hA : Agree B m2 m3)
    (hnd : ∀ y ∈ flattenNeed nd, y < B ∧ y ∉ flattenNeed n)
    (hup : ∀ u, up = some u → u.1 < B ∧ u.1 ∉ flattenNeed n) : Holds nd v m3 ∧ UpOK up v m3 := by
  have hget : ∀ y, y < B → y ∉ flattenNeed n → HoonMap.get m3 y = HoonMap.get m y := fun y hy hn =>
    (hA y hy).trans (fillNeed_get f n w m m2 hf y hn)
  refine ⟨Holds.congr nd v m m3 (fun y hy => hget y (hnd y hy).1 (hnd y hy).2) hpre.1, fun u hu => ?_⟩
  obtain ⟨w', hw', hs⟩ := hpre.2 u hu
  exact ⟨w', by rw [read_congr (hget u.1 (hup u hu).1 (hup u hu).2)]; exact hw', hs⟩

/-! ## 4. `+kern-need` and the `%none` branch -/

/-- **`+kern-need`** (Hoon line 5141) read through a renaming `u` that keeps the registers of the need and the
new ones: only `re-gen` grows, the ops name registers below the new `re-gen`, define registers of the need and
new ones, and fill the need from the noun in `u r`. -/
theorem kern_sdo (u : Nat → Nat) {r : Nat} {n : Need} {g g' : Gen TM} {ops : List Pole}
    (h : kernNeed r n g = some (ops, g')) (hnd : (flattenNeed n).Nodup) (hr : r < g.re)
    (hlt : ∀ x ∈ flattenNeed n, x < g.re) (hun : ∀ x ∈ flattenNeed n, u x = x)
    (hnew : ∀ x, g.re ≤ x → u x = x) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x < g'.re) ∧
    (∀ p ∈ ops, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed n ∨ g.re ≤ d) ∧
    KDo g.re (u r) (ops.map (renPole u)) n := by
  obtain ⟨K, hops, hg, hre, hreg, hsem⟩ := kernLoop_sem u n hnd hun r [] g g' ops h hr hlt
  rw [List.append_nil] at hops
  subst hops
  refine ⟨hg, hre, hreg, fun p hp d hd => ?_, hsem (fun x hx _ => hnew x hx)⟩
  rcases (kernLoop_dfs n r [] g g' _ h).2 p hp with h0 | h0
  · cases h0
  · rcases h0 d hd with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1.1

theorem at1_nil (o x : Nat) : at1 o [] x = [] := by unfold at1; split <;> rfl

/-- A step that only raises `re-gen`, then `+add-ops`. -/
theorem prep_re_add {g g1 g' : Gen TM} {o : Nat} {ops : List Pole} (hg : g1 = { g with re := g1.re })
    (hre : g.re ≤ g1.re) (hd : g.drop = false) (ha : addOps o ops g1 = some ((), g')) :
    Prep (at1 o ops) g g' := by
  have hd1 : g1.drop = false := by rw [hg]; exact hd
  have h0 : Prep (fun _ => []) g g1 := by rw [hg]; exact Prep.re g _ hre
  exact (h0.trans (prep_addOps g1 g' o ops hd1 ha)).of_eq (fun x => by simp [at1])

/-- **The `%none` branch of `sure-loop`** (Hoon lines 6834 to 6845) at a block: nothing for a need `%none`;
otherwise the need is filled from the register of `.up`, down the axis. -/
theorem sureNoneG_sem (o : Nat) (f : Form) (u : Nat → Nat) (up : Option (Nat × Nat × Nat)) (tgt : Need)
    (g g' : Gen TM) (h : sureNoneG o up tgt g = some ((), g')) (hd : g.drop = false)
    (hnd : (flattenNeed tgt).Nodup) (hlt : ∀ y ∈ flattenNeed tgt, y < g.re)
    (hup : ∀ u', up = some u' → u'.1 < g.re ∧ 1 ≤ u'.2.1 ∧ u u'.1 = u'.1)
    (hut : ∀ y ∈ flattenNeed tgt, u y = y) (hun : ∀ y, g.re ≤ y → u y = y) (hw : WholeOn f tgt) :
    ∃ K, Prep (at1 o K) g g' ∧ (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y < g'.re) ∧
      (∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed tgt ∨ g.re ≤ d) ∧
      ∀ v, SDo g.re (K.map (renPole u)) (fun m => UpOK up v m) (fillNeed f tgt v) := by
  unfold sureNoneG at h
  by_cases ht : tgt = Need.none
  · rw [if_pos ht] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    subst ht
    refine ⟨[], (Prep.refl g).of_eq (fun x => (at1_nil o x).symm), fun p hp => (by cases hp),
      fun p hp => (by cases hp), fun v => ?_⟩
    exact (SDo.nil g.re _).congr (fun m _ => (fillNeed_none f v m).symm)
  · rw [if_neg ht] at h
    cases up with
    | none => simp [crashM] at h
    | some u' =>
      obtain ⟨r, a, pos⟩ := u'
      obtain ⟨hr, ha, hur⟩ := hup _ rfl
      obtain ⟨ops, g1, hk, hadd⟩ := bindC_some h
      have hfl := flatten_fromPath tgt a ha
      obtain ⟨hg1, hre1, hreg, hdfs, hK⟩ := kern_sdo u hk (by rw [hfl]; exact hnd) hr
        (fun x hx => hlt x (by rw [hfl] at hx; exact hx)) (fun x hx => hut x (by rw [hfl] at hx; exact hx)) hun
      have hP := prep_re_add hg1 hre1 hd hadd
      refine ⟨ops, hP, fun p hp y hy => Nat.lt_of_lt_of_le (hreg p hp y hy) ?_, fun p hp d hd' => ?_, fun v => ?_⟩
      · have hd1 : g1.drop = false := by rw [hg1]; exact hd
        exact (prep_addOps g1 g' o ops hd1 hadd).re_le
      · rcases hdfs p hp d hd' with h1 | h1
        · exact Or.inl (by rw [hfl] at h1; exact h1)
        · exact Or.inr h1
      · intro σ O scry st tr m hp
        obtain ⟨w, hw', hs⟩ := hp _ rfl
        have a' := hK σ O scry st tr m w (by rw [hur]; exact hw')
        rw [fillNeed_fromPath whole tgt a ha w v m hs] at a'
        rw [hw.fill v m]
        exact a'

end Formalization.SkaModel.RunSpec
