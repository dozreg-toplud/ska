import proofs.Sound.Compile.FinCoSim

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Toward `CoerceSim`: what the ops of `sure-loop` do

The ops that `sure-loop` of `+coerce-sure` puts in front of a block that is no soft label fill the
need of the entry from the registers of the input need, in the form that takes a `%lax` part in parts exactly where
`+lax-parts` is taken.

The fact that makes `+lax-parts` sound is (LAXFLAT), `laxFlat`: below a `%lax` of the need of an entry there is no
cell, only `%lax`, `%this`, `%none`.  It is a hypothesis here; without it `fillNeed` in parts falls back to the whole
noun where the ops crash.  Imported by no top. -/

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
  PlainOps K ∧ ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs), pre m →
    match F m with
    | none => ∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st)
    | some m2 => ∃ m3, runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) ∧ Agree B m2 m3

theorem SDo.nil (B : Nat) (pre : Regs → Prop) : SDo B [] pre some := by
  refine ⟨PlainOps.nil, ?_⟩
  intro σ O scry st tr m _
  exact ⟨m, runOps_nil O scry st m tr, Agree.refl _ _⟩

theorem SDo.congr {B : Nat} {K : List Pole} {pre : Regs → Prop} {F F' : Regs → Option Regs} (h : SDo B K pre F)
    (e : ∀ m, pre m → F m = F' m) : SDo B K pre F' := by
  refine ⟨h.1, ?_⟩
  intro σ O scry st tr m hp
  have a := h.2 σ O scry st tr m hp
  rw [e m hp] at a
  exact a

theorem SDo.weaken {B B' : Nat} {K : List Pole} {pre pre' : Regs → Prop} {F : Regs → Option Regs}
    (h : SDo B K pre F) (hB : B' ≤ B) (hp : ∀ m, pre' m → pre m) : SDo B' K pre' F := by
  refine ⟨h.1, ?_⟩
  intro σ O scry st tr m hm
  have a := h.2 σ O scry st tr m (hp m hm)
  cases e : F m with
  | none => rw [e] at a; exact a
  | some m2 =>
    rw [e] at a
    obtain ⟨m3, h3, hA⟩ := a
    exact ⟨m3, h3, hA.le hB⟩

/-- No store meets the premise. -/
theorem SDo.absurd {B : Nat} {K : List Pole} {pre : Regs → Prop} {F : Regs → Option Regs}
    (hK : PlainOps K) (h : ∀ m, ¬ pre m) : SDo B K pre F := ⟨hK, fun σ O scry st tr m hp => (h m hp).elim⟩

/-- **Two lists of ops in a row**: the ops put later (`K2`) run first. -/
theorem SDo.seq {B : Nat} {K1 K2 : List Pole} {pre1 pre2 : Regs → Prop} {F1 F2 : Regs → Option Regs}
    (h2 : SDo B K2 pre2 F2) (h1 : SDo B K1 pre1 F1)
    (hkeep : ∀ m m2 m3, pre2 m → pre1 m → F2 m = some m2 → Agree B m2 m3 → pre1 m3)
    (hagree : ∀ m m', Agree B m m' → FRel B (F1 m) (F1 m')) :
    SDo B (K2 ++ K1) (fun m => pre2 m ∧ pre1 m) (fun m => (F2 m).bind F1) := by
  refine ⟨h2.1.append h1.1, ?_⟩
  intro σ O scry st tr m hp
  have a := h2.2 σ O scry st tr m hp.1
  dsimp only
  rw [runOps_append_end O scry K2 h2.1.ends]
  cases e2 : F2 m with
  | none =>
    rw [e2] at a
    obtain ⟨m3, hk⟩ := a
    exact ⟨m3, by rw [hk]; rfl⟩
  | some m2 =>
    rw [e2] at a
    obtain ⟨m3, hk, hA⟩ := a
    rw [hk]
    have b := h1.2 σ O scry st tr m3 (hkeep m m2 m3 hp.1 hp.2 e2 hA)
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
  ⟨h.1, fun σ O scry st tr m hp => h.2 σ O scry st tr m w hp⟩

/-- `[%mov r d]` on a store where `r` holds `v`. -/
theorem SDo.mov (B r d : Nat) (v : Noun) :
    SDo B [Pole.mov r d] (fun m => read r m = some v) (fun m => some (HoonMap.put m d (some v))) := by
  refine ⟨PlainOps.cons rfl PlainOps.nil, ?_⟩
  intro σ O scry st tr m hp
  exact ⟨_, by rw [runOps_mov O scry st tr r d [] m v hp]; exact runOps_nil O scry st _ tr, Agree.refl _ _⟩

/-- The ops of `+lax-parts`. -/
theorem SDo.laxParts (B g r : Nat) :
    SDo B (laxPartsOps g r) (fun _ => True)
      (fun m => some (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0)))) := by
  refine ⟨PlainOps.cons rfl (PlainOps.cons rfl PlainOps.nil), ?_⟩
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

/-- **`+kern-need`** read through a renaming `u` that keeps the registers of the need and the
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

/-- **The `%none` branch of `sure-loop`** at a block: nothing for a need `%none`;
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
  · rw [ite_eq_left ht] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    subst ht
    refine ⟨[], (Prep.refl g).of_eq (fun x => (at1_nil o x).symm), fun p hp => (by cases hp),
      fun p hp => (by cases hp), fun v => ?_⟩
    exact (SDo.nil g.re _).congr (fun m _ => (fillNeed_none f v m).symm)
  · rw [ite_eq_right ht] at h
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
      · refine ⟨hK.1, ?_⟩
        intro σ O scry st tr m hp
        obtain ⟨w, hw', hs⟩ := hp _ rfl
        have a' := hK.2 σ O scry st tr m w (by rw [hur]; exact hw')
        rw [fillNeed_fromPath whole tgt a ha w v m hs] at a'
        rw [hw.fill v m]
        exact a'

/-! ## 5. What `sure-loop` leaves at a block -/

/-- The premise of `sure-loop` on the store: the registers of the input need hold the parts of the noun, and
`.up` holds a noun with it at the axis. -/
def Pre (nd : Need) (up : Option (Nat × Nat × Nat)) (v : Noun) (m : Regs) : Prop := Holds nd v m ∧ UpOK up v m

/-- The ops `K` are what a step puts in front of the block `o`: they name registers below the new `re-gen`
and define registers of `D` and new ones. -/
def OutK (o : Nat) (g g' : Gen TM) (D : Nat → Prop) (K : List Pole) : Prop :=
  Prep (at1 o K) g g' ∧ (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y < g'.re) ∧
    (∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → D d ∨ g.re ≤ d)

theorem OutK.nil (o : Nat) (g : Gen TM) (D : Nat → Prop) : OutK o g g D [] :=
  ⟨(Prep.refl g).of_eq (fun x => (at1_nil o x).symm), fun p hp => (by cases hp), fun p hp => (by cases hp)⟩

theorem OutK.re_le {o : Nat} {g g' : Gen TM} {D : Nat → Prop} {K : List Pole} (h : OutK o g g' D K) :
    g.re ≤ g'.re := h.1.re_le

theorem OutK.drop {o : Nat} {g g' : Gen TM} {D : Nat → Prop} {K : List Pole} (h : OutK o g g' D K) :
    g'.drop = g.drop := Prep.drop h.1

theorem OutK.mono {o : Nat} {g g' : Gen TM} {D D' : Nat → Prop} {K : List Pole} (h : OutK o g g' D K)
    (hD : ∀ d, D d → D' d) : OutK o g g' D' K :=
  ⟨h.1, h.2.1, fun p hp d hd => (h.2.2 p hp d hd).imp (hD d) id⟩

/-- Two steps in a row: the ops put later are in front. -/
theorem OutK.seq {o : Nat} {g g1 g' : Gen TM} {D : Nat → Prop} {K1 K2 : List Pole} (h1 : OutK o g g1 D K1)
    (h2 : OutK o g1 g' D K2) : OutK o g g' D (K2 ++ K1) := by
  refine ⟨(h1.1.trans h2.1).of_eq (fun x => at1_append o K2 K1 x), fun p hp y hy => ?_, fun p hp d hd => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact h2.2.1 p hp y hy
    · exact Nat.lt_of_lt_of_le (h1.2.1 p hp y hy) h2.re_le
  · rcases List.mem_append.1 hp with hp | hp
    · exact (h2.2.2 p hp d hd).imp id (fun h => Nat.le_trans h1.re_le h)
    · exact h1.2.2 p hp d hd

/-- `+add-ops` of ops over old registers. -/
theorem OutK.add {o : Nat} {g g' : Gen TM} {D : Nat → Prop} {ops : List Pole} (hd : g.drop = false)
    (h : addOps o ops g = some ((), g')) (hr : ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p, y < g.re)
    (hdf : ∀ p ∈ ops, ∀ d, Opt.aliasDst p = some d → D d ∨ g.re ≤ d) : OutK o g g' D ops := by
  have hP : Prep (at1 o ops) g g' := prep_addOps g g' o ops hd h
  exact ⟨hP, fun p hp y hy => Nat.lt_of_lt_of_le (hr p hp y hy) hP.re_le, hdf⟩

theorem map_ren_id {u : Nat → Nat} : ∀ {K : List Pole}, (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, u x = x) →
    K.map (renPole u) = K
  | [], _ => rfl
  | p :: K, h => by
    rw [List.map_cons, renPole_id u p (h p (by simp)), map_ren_id (fun q hq => h q (by simp [hq]))]

theorem nodup_parts {l1 l2 : List Nat} (h : (l1 ++ l2).Nodup) : l1.Nodup ∧ l2.Nodup ∧ ∀ y ∈ l1, y ∉ l2 := by
  rw [List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun y hy hy2 => h.2.2 y hy y hy2 rfl⟩

/-- What `sure-loop` assumes of the state and of its arguments: the state emits code; the registers of the need
of the entry are old, none twice, and (LAXFLAT); the registers of the input need and of `.up` are old and
apart from them; the renaming keeps all of these and the new registers. -/
structure SureIn (u : Nat → Nat) (g : Gen TM) (up : Option (Nat × Nat × Nat)) (nd tgt : Need) : Prop where
  drop : g.drop = false
  nodup : (flattenNeed tgt).Nodup
  tlt : ∀ y ∈ flattenNeed tgt, y < g.re
  ndr : ∀ y ∈ flattenNeed nd, y < g.re ∧ y ∉ flattenNeed tgt ∧ u y = y
  upr : ∀ u', up = some u' → u'.1 < g.re ∧ u'.1 ∉ flattenNeed tgt ∧ 1 ≤ u'.2.1 ∧ u u'.1 = u'.1
  ut : ∀ y ∈ flattenNeed tgt, u y = y
  un : ∀ y, g.re ≤ y → u y = y
  flat : laxFlat tgt = true

/-- The same at a later state, for parts of the two needs and a `.up` that is the old one deeper or a register
of the input need. -/
theorem SureIn.sub {u : Nat → Nat} {g g1 : Gen TM} {up up1 : Option (Nat × Nat × Nat)} {nd tgt nd1 tgt1 : Need}
    (h : SureIn u g up nd tgt) (hre : g.re ≤ g1.re) (hd : g1.drop = false)
    (ht : ∀ y ∈ flattenNeed tgt1, y ∈ flattenNeed tgt) (htn : (flattenNeed tgt1).Nodup)
    (hn : ∀ y ∈ flattenNeed nd1, y ∈ flattenNeed nd)
    (hu : ∀ u', up1 = some u' → 1 ≤ u'.2.1 ∧ ((∃ u0, up = some u0 ∧ u0.1 = u'.1) ∨ u'.1 ∈ flattenNeed nd))
    (hf : laxFlat tgt1 = true) : SureIn u g1 up1 nd1 tgt1 := by
  refine ⟨hd, htn, fun y hy => Nat.lt_of_lt_of_le (h.tlt y (ht y hy)) hre, fun y hy => ?_, fun u' hu' => ?_,
    fun y hy => h.ut y (ht y hy), fun y hy => h.un y (Nat.le_trans hre hy), hf⟩
  · have a := h.ndr y (hn y hy)
    exact ⟨Nat.lt_of_lt_of_le a.1 hre, fun e => a.2.1 (ht y e), a.2.2⟩
  · obtain ⟨h1, h2⟩ := hu u' hu'
    rcases h2 with ⟨u0, e0, e1⟩ | h2
    · have a := h.upr u0 e0
      rw [e1] at a
      exact ⟨Nat.lt_of_lt_of_le a.1 hre, fun e => a.2.1 (ht _ e), h1, a.2.2.2⟩
    · have a := h.ndr _ h2
      exact ⟨Nat.lt_of_lt_of_le a.1 hre, fun e => a.2.1 (ht _ e), h1, a.2.2⟩

theorem upDown_hu {up : Option (Nat × Nat × Nat)} {a : Nat} (ha : 1 ≤ a) (nd : Need)
    (h0 : ∀ u0, up = some u0 → 1 ≤ u0.2.1) :
    ∀ u', upDownS up a = some u' → 1 ≤ u'.2.1 ∧ ((∃ u0, up = some u0 ∧ u0.1 = u'.1) ∨ u'.1 ∈ flattenNeed nd) := by
  intro u' hu'
  cases up with
  | none => cases hu'
  | some u0 =>
    have e : (u0.1, Hoon.pegF u0.2.1 a, u0.2.2) = u' := by simpa [upDownS] using hu'
    subst e
    exact ⟨Nat.le_trans (h0 u0 rfl) (zpeg_ge _ a ha), Or.inl ⟨u0, rfl, rfl⟩⟩

/-- `.up` one step down holds the head and the tail. -/
theorem upOK_down {up : Option (Nat × Nat × Nat)} {a b : Noun} {m : Regs} (h : UpOK up (Noun.cell a b) m)
    (h0 : ∀ u0, up = some u0 → 1 ≤ u0.2.1) : UpOK (upDownS up 2) a m ∧ UpOK (upDownS up 3) b m := by
  cases up with
  | none => constructor <;> intro u hu <;> cases hu
  | some u0 =>
    obtain ⟨w, hw, hs⟩ := h u0 rfl
    have h1 := h0 u0 rfl
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have e : (u0.1, Hoon.pegF u0.2.1 2, u0.2.2) = u := by simpa [upDownS] using hu
      subst e
      refine ⟨w, hw, ?_⟩
      show slot? (Hoon.pegF u0.2.1 2) w = some a
      rw [slot_zpeg _ h1 w 2 (by decide), hs]
      show slot? 2 (Noun.cell a b) = some a
      rw [zslot_two]; rfl
    · have e : (u0.1, Hoon.pegF u0.2.1 3, u0.2.2) = u := by simpa [upDownS] using hu
      subst e
      refine ⟨w, hw, ?_⟩
      show slot? (Hoon.pegF u0.2.1 3) w = some b
      rw [slot_zpeg _ h1 w 3 (by decide), hs]
      show slot? 3 (Noun.cell a b) = some b
      rw [zslot_three]; rfl

/-- The register of a `%both` is `.up` for its head and its tail. -/
theorem upOK_both {r x : Nat} {a b : Noun} {m : Regs} (h : HoonMap.get m r = some (some (Noun.cell a b))) :
    UpOK (some (r, 2, x)) a m ∧ UpOK (some (r, 3, x)) b m := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · cases hu
    exact ⟨_, read_of_get h, by show slot? 2 (Noun.cell a b) = some a; rw [zslot_two]; rfl⟩
  · cases hu
    exact ⟨_, read_of_get h, by show slot? 3 (Noun.cell a b) = some b; rw [zslot_three]; rfl⟩

/-- **Two runs of `sure-loop` in a row** for the head and the tail: the ops of the second are in front, and
together they fill the pair of the two needs. -/
theorem two_out {o : Nat} {u : Nat → Nat} {f : Form} {g g1 g' : Gen TM} {p q tp tq : Need}
    {up1 up2 : Option (Nat × Nat × Nat)} {K1 K2 : List Pole}
    (k1 : OutK o g g1 (· ∈ flattenNeed tp) K1) (k2 : OutK o g1 g' (· ∈ flattenNeed tq) K2)
    (s1 : ∀ v, SDo g.re (K1.map (renPole u)) (Pre p up1 v) (fillNeed f tp v))
    (s2 : ∀ v, SDo g1.re (K2.map (renPole u)) (Pre q up2 v) (fillNeed f tq v))
    (hp : ∀ y ∈ flattenNeed p, y < g.re ∧ y ∉ flattenNeed tq)
    (hup : ∀ u', up1 = some u' → u'.1 < g.re ∧ u'.1 ∉ flattenNeed tq)
    (hap : ∀ y ∈ flattenNeed tp, y ∉ flattenNeed tq) :
    OutK o g g' (fun d => d ∈ flattenNeed tp ∨ d ∈ flattenNeed tq) (K2 ++ K1) ∧
    ∀ a b, SDo g.re ((K2 ++ K1).map (renPole u)) (fun m => Pre p up1 a m ∧ Pre q up2 b m)
      (fillNeed f (Need.pair tp tq) (Noun.cell a b)) := by
  refine ⟨(k1.mono (fun d hd => Or.inl hd)).seq (k2.mono (fun d hd => Or.inr hd)), fun a b => ?_⟩
  have s := SDo.seq ((s2 b).weaken k1.re_le (fun m h => h)) (s1 a)
    (fun m m2 m3 _ h1 hf hA => pre_keep h1 hf hA hp hup) (fun m m' hA => FRel.fillNeed f tp a hA)
  rw [List.map_append]
  refine (s.weaken (Nat.le_refl _) (fun m h => ⟨h.2, h.1⟩)).congr (fun m _ => ?_)
  have e : fillNeed f (Need.pair tp tq) (Noun.cell a b) m = (fillNeed f tp a m).bind (fillNeed f tq b) := by
    simp only [fillNeed]
  rw [e]
  exact (fillNeed_comm f (fillNeed f tq b) tp a m (fun r hr x m' => fillNeed_put f r x tq b m' (hap r hr))).symm

/-- A `%lax` part in parts, with no cell below: the two parts, then the flag and 0 in the register. -/
theorem fill_laxParts (f : Form) (g r : Nat) (th tt : Need) (a b : Noun) (m : Regs) (hw : f.isWhole g = false)
    (hr : f.rest r = A 0) (hh : flatN th = true) (ht : flatN tt = true)
    (hg : g ∉ flattenNeed th ∧ g ∉ flattenNeed tt) (hrn : r ∉ flattenNeed th ∧ r ∉ flattenNeed tt) :
    fillNeed f (Need.lax g r th tt) (Noun.cell a b) m =
      (fillNeed f (Need.pair th tt) (Noun.cell a b) m).bind
        (fun m => some (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0)))) := by
  rw [fillNeed_lax_cell, ite_eq_right (by simp [hw, flatN_fits th a hh, flatN_fits tt b ht]), hr,
    fillNeed_put f r _ th a _ hrn.1, fillNeed_put f g _ th a _ hg.1]
  have e : fillNeed f (Need.pair th tt) (Noun.cell a b) m = (fillNeed f th a m).bind (fillNeed f tt b) := by
    simp only [fillNeed]
  rw [e]
  cases e1 : fillNeed f th a m with
  | none => rfl
  | some m1 =>
    simp only [Option.map_some, Option.bind_some]
    rw [fillNeed_put f r _ tt b _ hrn.2, fillNeed_put f g _ tt b _ hg.2]
    cases fillNeed f tt b m1 <;> rfl

/-- A `%both` part: the two parts, then the noun in the register. -/
theorem fill_bothMov (f : Form) (d : Nat) (th tt : Need) (a b : Noun) (m : Regs)
    (hd : d ∉ flattenNeed th ∧ d ∉ flattenNeed tt) :
    fillNeed f (Need.both d th tt) (Noun.cell a b) m =
      (fillNeed f (Need.pair th tt) (Noun.cell a b) m).bind
        (fun m => some (HoonMap.put m d (some (Noun.cell a b)))) := by
  have e : fillNeed f (Need.pair th tt) (Noun.cell a b) m = (fillNeed f th a m).bind (fillNeed f tt b) := by
    simp only [fillNeed]
  have e' : fillNeed f (Need.both d th tt) (Noun.cell a b) m =
      (fillNeed f th a (HoonMap.put m d (some (Noun.cell a b)))).bind (fillNeed f tt b) := by
    simp only [fillNeed]
  rw [e, e', fillNeed_put f d _ th a _ hd.1]
  cases e1 : fillNeed f th a m with
  | none => rfl
  | some m1 =>
    simp only [Option.map_some, Option.bind_some]
    rw [fillNeed_put f d _ tt b _ hd.2]
    cases fillNeed f tt b m1 <;> rfl

theorem FormFor.of_none {f : Form} {tgt : Need} (h : FormFor f Need.none tgt) : WholeOn f tgt := by
  cases tgt <;> exact h

theorem FormFor.of_this {f : Form} {r : Nat} {tgt : Need} (h : FormFor f (Need.this r) tgt) : WholeOn f tgt := by
  cases tgt <;> exact h

/-- The `%none` branch, under the premise of `sure-loop`. -/
theorem sureNone_out (o : Nat) (f : Form) (u : Nat → Nat) {up : Option (Nat × Nat × Nat)} {nd tgt : Need}
    {g g' : Gen TM} (h : sureNoneG o up tgt g = some ((), g')) (hI : SureIn u g up nd tgt) (hw : WholeOn f tgt) :
    ∃ K, OutK o g g' (· ∈ flattenNeed tgt) K ∧
      ∀ v, SDo g.re (K.map (renPole u)) (Pre nd up v) (fillNeed f tgt v) := by
  obtain ⟨K, hP, hR, hD, hS⟩ := sureNoneG_sem o f u up tgt g g' h hI.drop hI.nodup hI.tlt
    (fun u' hu => ⟨(hI.upr u' hu).1, (hI.upr u' hu).2.2.1, (hI.upr u' hu).2.2.2⟩) hI.ut hI.un hw
  exact ⟨K, ⟨hP, hR, hD⟩, fun v => (hS v).weaken (Nat.le_refl _) (fun m hm => hm.2)⟩

/-- `+kern-need` from a register that holds the noun, then `+add-ops`. -/
theorem kern_out (o : Nat) (f : Form) (u : Nat → Nat) {up : Option (Nat × Nat × Nat)} {nd tgt : Need} {r : Nat}
    {g g1 g' : Gen TM} {ops : List Pole} (hk : kernNeed r tgt g = some (ops, g1))
    (hadd : addOps o ops g1 = some ((), g')) (hI : SureIn u g up nd tgt) (hr : r < g.re ∧ u r = r)
    (hw : WholeOn f tgt) :
    OutK o g g' (· ∈ flattenNeed tgt) ops ∧
      ∀ v, SDo g.re (ops.map (renPole u)) (fun m => read r m = some v) (fillNeed f tgt v) := by
  obtain ⟨hg1, hre1, hreg, hdfs, hK⟩ := kern_sdo u hk hI.nodup hr.1 hI.tlt hI.ut hI.un
  have hP := prep_re_add hg1 hre1 hI.drop hadd
  have hd1 : g1.drop = false := by rw [hg1]; exact hI.drop
  refine ⟨⟨hP, fun p hp y hy => Nat.lt_of_lt_of_le (hreg p hp y hy) (prep_addOps g1 g' o ops hd1 hadd).re_le, hdfs⟩,
    fun v => ?_⟩
  rw [hr.2] at hK
  exact (SDo.ofKDo hK v).congr (fun m _ => (hw.fill v m).symm)

/-! ## 6. The law of `sure-loop` at a block -/

/-- **(B1) `sure-loop` at a block** (`sof` is `~`): the ops it puts in front of the
block fill the need of the entry from the registers of the input need, on a store where those hold the parts of
the noun (and `.up` a noun with it at the axis), in a form that takes a `%lax` part in parts exactly where
`+lax-parts` is taken (`FormFor`).  Every branch is covered: `+lax-parts` under (LAXFLAT), and the
`.up` path. -/
theorem sureLoopG_sem (o : Nat) (f : Form) (u : Nat → Nat) :
    ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (g g' : Gen TM),
      sureLoopG o up x nd tgt g = some ((), g') → SureIn u g up nd tgt → FormFor f nd tgt →
      ∃ K, OutK o g g' (· ∈ flattenNeed tgt) K ∧
        ∀ v, SDo g.re (K.map (renPole u)) (Pre nd up v) (fillNeed f tgt v)
  | Need.none, up, x, tgt, g, g', h, hI, hF => by
    simp only [sureLoopG] at h
    exact sureNone_out o f u h hI hF.of_none
  | Need.lax _ _ _ _, up, x, tgt, g, g', h, hI, hF => by
    simp only [sureLoopG] at h
    simp [crashM] at h
  | Need.this r, up, x, tgt, g, g', h, hI, hF => by
    simp only [sureLoopG] at h
    obtain ⟨ops, g1, hk, hadd⟩ := bindC_some h
    have hr := hI.ndr r (by simp [flattenNeed])
    obtain ⟨k, s⟩ := kern_out o f u hk hadd hI ⟨hr.1, hr.2.2⟩ hF.of_this
    exact ⟨ops, k, fun v => (s v).weaken (Nat.le_refl _) (fun m hm => read_of_get (Holds.this_iff.1 hm.1))⟩
  | Need.pair p q, up, x, tgt, g, g', h, hI, hF => by
    have hup0 : ∀ u0, up = some u0 → 1 ≤ u0.2.1 := fun u0 e => (hI.upr u0 e).2.2.1
    cases tgt with
    | none =>
      simp only [sureLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨[], OutK.nil o g _, fun v => (SDo.nil g.re _).congr (fun m _ => (fillNeed_none f v m).symm)⟩
    | this d =>
      simp only [sureLoopG] at h
      exact sureNone_out o f u h hI hF
    | both d th tt =>
      simp only [sureLoopG] at h
      exact sureNone_out o f u h hI hF
    | pair tp tq =>
      simp only [sureLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hF' : FormFor f p tp ∧ FormFor f q tq := hF
      have hfl : laxFlat tp = true ∧ laxFlat tq = true := by simpa [laxFlat] using hI.flat
      obtain ⟨n1, n2, hap⟩ := nodup_parts (show (flattenNeed tp ++ flattenNeed tq).Nodup from hI.nodup)
      have hW1 : SureIn u g (upDownS up 2) p (Need.pair tp tq) := hI.sub (Nat.le_refl _) hI.drop (fun y hy => hy)
        hI.nodup (fun y hy => by simp [flattenNeed, hy]) (upDown_hu (by decide) _ hup0) hI.flat
      have hI1 : SureIn u g (upDownS up 2) p tp := hW1.sub (Nat.le_refl _) hI.drop
        (fun y hy => by simp [flattenNeed, hy]) n1 (fun y hy => hy)
        (fun u' hu' => ⟨(hW1.upr u' hu').2.2.1, Or.inl ⟨u', hu', rfl⟩⟩) hfl.1
      obtain ⟨K1, k1, s1⟩ := sureLoopG_sem o f u p _ _ tp g g1 h1 hI1 hF'.1
      have hI2 : SureIn u g1 (upDownS up 3) q tq := hI.sub k1.re_le (by rw [k1.drop]; exact hI.drop)
        (fun y hy => by simp [flattenNeed, hy]) n2 (fun y hy => by simp [flattenNeed, hy])
        (upDown_hu (by decide) _ hup0) hfl.2
      obtain ⟨K2, k2, s2⟩ := sureLoopG_sem o f u q _ _ tq g1 g' h2 hI2 hF'.2
      obtain ⟨kk, ss⟩ := two_out k1 k2 s1 s2
        (fun y hy => ⟨(hW1.ndr y hy).1, fun e => (hW1.ndr y hy).2.1 (by simp [flattenNeed, e])⟩)
        (fun u' hu' => ⟨(hW1.upr u' hu').1, fun e => (hW1.upr u' hu').2.1 (by simp [flattenNeed, e])⟩) hap
      refine ⟨K2 ++ K1, kk.mono (fun d hd => by simpa [flattenNeed] using hd), fun v => ?_⟩
      cases v with
      | atom k => exact SDo.absurd (ss (A 0) (A 0)).1 (fun m hm => hm.1)
      | cell a b =>
        exact (ss a b).weaken (Nat.le_refl _) (fun m hm =>
          ⟨⟨hm.1.1, (upOK_down hm.2 hup0).1⟩, ⟨hm.1.2, (upOK_down hm.2 hup0).2⟩⟩)
    | lax gg rr th tt =>
      simp only [sureLoopG] at h
      obtain ⟨u0, g0, h0, h⟩ := bindC_some h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      obtain ⟨hwg, hrr, hF1, hF2⟩ :
        f.isWhole gg = false ∧ f.rest rr = A 0 ∧ FormFor f p th ∧ FormFor f q tt := hF
      have hfl : flatN th = true ∧ flatN tt = true := by simpa [laxFlat] using hI.flat
      have hnd : (gg :: rr :: (flattenNeed th ++ flattenNeed tt)).Nodup := hI.nodup
      have hnd1 := List.nodup_cons.1 hnd
      have hnd2 := List.nodup_cons.1 hnd1.2
      obtain ⟨n1, n2, hap⟩ := nodup_parts hnd2.2
      have hgg : gg ∉ flattenNeed th ∧ gg ∉ flattenNeed tt :=
        ⟨fun e => hnd1.1 (by simp [e]), fun e => hnd1.1 (by simp [e])⟩
      have hrn : rr ∉ flattenNeed th ∧ rr ∉ flattenNeed tt :=
        ⟨fun e => hnd2.1 (by simp [e]), fun e => hnd2.1 (by simp [e])⟩
      have k0 : OutK o g g0 (· ∈ flattenNeed (Need.lax gg rr th tt)) (laxPartsOps gg rr) :=
        OutK.add hI.drop h0
          (fun p hp y hy => by
            simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp only [Opt.poleRegs, List.mem_singleton] at hy
              subst hy; exact hI.tlt _ (by simp [flattenNeed])
            · simp only [Opt.poleRegs, List.mem_singleton] at hy
              subst hy; exact hI.tlt _ (by simp [flattenNeed]))
          (fun p hp d hd => by
            simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp only [Opt.aliasDst, Option.some.injEq] at hd
              subst hd; exact Or.inl (by simp [flattenNeed])
            · simp only [Opt.aliasDst, Option.some.injEq] at hd
              subst hd; exact Or.inl (by simp [flattenNeed]))
      have hd0 : g0.drop = false := by rw [k0.drop]; exact hI.drop
      have hW1 : SureIn u g0 (upDownS up 2) p (Need.lax gg rr th tt) := hI.sub k0.re_le hd0 (fun y hy => hy)
        hI.nodup (fun y hy => by simp [flattenNeed, hy]) (upDown_hu (by decide) _ hup0) hI.flat
      have hI1 : SureIn u g0 (upDownS up 2) p th := hW1.sub (Nat.le_refl _) hd0
        (fun y hy => by simp [flattenNeed, hy]) n1 (fun y hy => hy)
        (fun u' hu' => ⟨(hW1.upr u' hu').2.2.1, Or.inl ⟨u', hu', rfl⟩⟩) (flatN_laxFlat th hfl.1)
      obtain ⟨K1, k1, s1⟩ := sureLoopG_sem o f u p _ _ th g0 g1 h1 hI1 hF1
      have hI2 : SureIn u g1 (upDownS up 3) q tt := hI.sub (Nat.le_trans k0.re_le k1.re_le)
        (by rw [k1.drop]; exact hd0) (fun y hy => by simp [flattenNeed, hy]) n2
        (fun y hy => by simp [flattenNeed, hy]) (upDown_hu (by decide) _ hup0) (flatN_laxFlat tt hfl.2)
      obtain ⟨K2, k2, s2⟩ := sureLoopG_sem o f u q _ _ tt g1 g' h2 hI2 hF2
      obtain ⟨kk, ss⟩ := two_out k1 k2 s1 s2
        (fun y hy => ⟨(hW1.ndr y hy).1, fun e => (hW1.ndr y hy).2.1 (by simp [flattenNeed, e])⟩)
        (fun u' hu' => ⟨(hW1.upr u' hu').1, fun e => (hW1.upr u' hu').2.1 (by simp [flattenNeed, e])⟩) hap
      refine ⟨(K2 ++ K1) ++ laxPartsOps gg rr,
        k0.seq (kk.mono (fun d hd => by
          simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hd))),
        fun v => ?_⟩
      cases v with
      | atom k => exact SDo.absurd (by
          rw [List.map_append]
          exact (ss (A 0) (A 0)).1.append (PlainOps.cons rfl (PlainOps.cons rfl PlainOps.nil))) (fun m hm => hm.1)
      | cell a b =>
        have hid : (laxPartsOps gg rr).map (renPole u) = laxPartsOps gg rr := map_ren_id (fun p hp y hy => by
          simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp only [Opt.poleRegs, List.mem_singleton] at hy
            subst hy; exact hI.ut _ (by simp [flattenNeed])
          · simp only [Opt.poleRegs, List.mem_singleton] at hy
            subst hy; exact hI.ut _ (by simp [flattenNeed]))
        rw [List.map_append, hid]
        have s3 := SDo.seq ((ss a b).weaken k0.re_le (fun m hm => hm)) (SDo.laxParts g.re gg rr)
          (fun _ _ _ _ _ _ _ => trivial) (fun m m' hA => (hA.put gg _).put rr _)
        refine (s3.weaken (Nat.le_refl _) (fun m hm =>
          ⟨⟨⟨hm.1.1, (upOK_down hm.2 hup0).1⟩, ⟨hm.1.2, (upOK_down hm.2 hup0).2⟩⟩, trivial⟩)).congr
          (fun m _ => ?_)
        exact (fill_laxParts f gg rr th tt a b m hwg hrr hfl.1 hfl.2 hgg hrn).symm
  | Need.both r hh t, up, x, tgt, g, g', h, hI, hF => by
    have hr := hI.ndr r (by simp [flattenNeed])
    cases tgt with
    | none =>
      simp only [sureLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨[], OutK.nil o g _, fun v => (SDo.nil g.re _).congr (fun m _ => (fillNeed_none f v m).symm)⟩
    | this d =>
      simp only [sureLoopG] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; simp [crashM] at h
      · rw [ite_eq_right hrd] at h
        have hd : d < g.re ∧ u d = d := ⟨hI.tlt d (by simp [flattenNeed]), hI.ut d (by simp [flattenNeed])⟩
        refine ⟨[Pole.mov r d], OutK.add hI.drop h
          (fun p hp y hy => by
            simp only [List.mem_singleton] at hp
            subst hp
            simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hr.1
            · exact hd.1)
          (fun p hp d' hd' => by
            simp only [List.mem_singleton] at hp
            subst hp
            simp only [Opt.aliasDst, Option.some.injEq] at hd'
            subst hd'; exact Or.inl (by simp [flattenNeed])), fun v => ?_⟩
        have hid : [Pole.mov r d].map (renPole u) = [Pole.mov r d] := by
          simp only [List.map_cons, List.map_nil, renPole, hr.2.2, hd.2]
        rw [hid]
        cases v with
        | atom k => exact SDo.absurd (PlainOps.cons rfl PlainOps.nil) (fun m hm => hm.1)
        | cell a b =>
          exact ((SDo.mov g.re r d (Noun.cell a b)).weaken (Nat.le_refl _)
            (fun m hm => read_of_get hm.1.1)).congr (fun m _ => (fillNeed_this f d _ m).symm)
    | lax gg d th tt =>
      simp only [sureLoopG] at h
      have hrd : r ≠ d := fun e => hr.2.1 (by simp [flattenNeed, e])
      have hk : kernNeed r (Need.lax gg d th tt) g = some (laxWholeOps r gg d th tt, g) := by
        show (if r = d then crashM else pure (laxWholeOps r gg d th tt ++ [])) g = _
        rw [ite_eq_right hrd, List.append_nil]; rfl
      obtain ⟨k, s⟩ := kern_out o f u hk h hI ⟨hr.1, hr.2.2⟩ hF
      refine ⟨_, k, fun v => ?_⟩
      cases v with
      | atom k => exact SDo.absurd (s (A 0)).1 (fun m hm => hm.1)
      | cell a b => exact (s _).weaken (Nat.le_refl _) (fun m hm => read_of_get hm.1.1)
    | pair tp tq =>
      simp only [sureLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hF' : FormFor f hh tp ∧ FormFor f t tq := hF
      have hfl : laxFlat tp = true ∧ laxFlat tq = true := by simpa [laxFlat] using hI.flat
      obtain ⟨n1, n2, hap⟩ := nodup_parts (show (flattenNeed tp ++ flattenNeed tq).Nodup from hI.nodup)
      have hW1 : SureIn u g (some (r, 2, x)) hh (Need.pair tp tq) := hI.sub (Nat.le_refl _) hI.drop
        (fun y hy => hy) hI.nodup (fun y hy => by simp [flattenNeed, hy])
        (fun u' hu' => by cases hu'; exact ⟨Nat.succ_le_succ (Nat.zero_le _), Or.inr (by simp [flattenNeed])⟩) hI.flat
      have hI1 : SureIn u g (some (r, 2, x)) hh tp := hW1.sub (Nat.le_refl _) hI.drop
        (fun y hy => by simp [flattenNeed, hy]) n1 (fun y hy => hy)
        (fun u' hu' => ⟨(hW1.upr u' hu').2.2.1, Or.inl ⟨u', hu', rfl⟩⟩) hfl.1
      obtain ⟨K1, k1, s1⟩ := sureLoopG_sem o f u hh _ _ tp g g1 h1 hI1 hF'.1
      have hI2 : SureIn u g1 (some (r, 3, x)) t tq := hI.sub k1.re_le (by rw [k1.drop]; exact hI.drop)
        (fun y hy => by simp [flattenNeed, hy]) n2 (fun y hy => by simp [flattenNeed, hy])
        (fun u' hu' => by cases hu'; exact ⟨Nat.succ_le_succ (Nat.zero_le _), Or.inr (by simp [flattenNeed])⟩) hfl.2
      obtain ⟨K2, k2, s2⟩ := sureLoopG_sem o f u t _ _ tq g1 g' h2 hI2 hF'.2
      obtain ⟨kk, ss⟩ := two_out k1 k2 s1 s2
        (fun y hy => ⟨(hW1.ndr y hy).1, fun e => (hW1.ndr y hy).2.1 (by simp [flattenNeed, e])⟩)
        (fun u' hu' => ⟨(hW1.upr u' hu').1, fun e => (hW1.upr u' hu').2.1 (by simp [flattenNeed, e])⟩) hap
      refine ⟨K2 ++ K1, kk.mono (fun d hd => by simpa [flattenNeed] using hd), fun v => ?_⟩
      cases v with
      | atom k => exact SDo.absurd (ss (A 0) (A 0)).1 (fun m hm => hm.1)
      | cell a b =>
        exact (ss a b).weaken (Nat.le_refl _) (fun m hm =>
          ⟨⟨hm.1.2.1, (upOK_both hm.1.1).1⟩, ⟨hm.1.2.2, (upOK_both hm.1.1).2⟩⟩)
    | both d th tt =>
      simp only [sureLoopG] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; simp [crashM] at h
      · rw [ite_eq_right hrd] at h
        obtain ⟨u0, g0, h0, h⟩ := bindC_some h
        obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
        have hF' : FormFor f hh th ∧ FormFor f t tt := hF
        have hfl : laxFlat th = true ∧ laxFlat tt = true := by simpa [laxFlat] using hI.flat
        have hnd1 := List.nodup_cons.1 (show (d :: (flattenNeed th ++ flattenNeed tt)).Nodup from hI.nodup)
        obtain ⟨n1, n2, hap⟩ := nodup_parts hnd1.2
        have hdn : d ∉ flattenNeed th ∧ d ∉ flattenNeed tt :=
          ⟨fun e => hnd1.1 (by simp [e]), fun e => hnd1.1 (by simp [e])⟩
        have hd : d < g.re ∧ u d = d := ⟨hI.tlt d (by simp [flattenNeed]), hI.ut d (by simp [flattenNeed])⟩
        have k0 : OutK o g g0 (· ∈ flattenNeed (Need.both d th tt)) [Pole.mov r d] :=
          OutK.add hI.drop h0
            (fun p hp y hy => by
              simp only [List.mem_singleton] at hp
              subst hp
              simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact hr.1
              · exact hd.1)
            (fun p hp d' hd' => by
              simp only [List.mem_singleton] at hp
              subst hp
              simp only [Opt.aliasDst, Option.some.injEq] at hd'
              subst hd'; exact Or.inl (by simp [flattenNeed]))
        have hd0 : g0.drop = false := by rw [k0.drop]; exact hI.drop
        have hW1 : SureIn u g0 (some (r, 2, x)) hh (Need.both d th tt) := hI.sub k0.re_le hd0
          (fun y hy => hy) hI.nodup (fun y hy => by simp [flattenNeed, hy])
          (fun u' hu' => by cases hu'; exact ⟨Nat.succ_le_succ (Nat.zero_le _), Or.inr (by simp [flattenNeed])⟩) hI.flat
        have hI1 : SureIn u g0 (some (r, 2, x)) hh th := hW1.sub (Nat.le_refl _) hd0
          (fun y hy => by simp [flattenNeed, hy]) n1 (fun y hy => hy)
          (fun u' hu' => ⟨(hW1.upr u' hu').2.2.1, Or.inl ⟨u', hu', rfl⟩⟩) hfl.1
        obtain ⟨K1, k1, s1⟩ := sureLoopG_sem o f u hh _ _ th g0 g1 h1 hI1 hF'.1
        have hI2 : SureIn u g1 (some (r, 3, x)) t tt := hI.sub (Nat.le_trans k0.re_le k1.re_le)
          (by rw [k1.drop]; exact hd0) (fun y hy => by simp [flattenNeed, hy]) n2
          (fun y hy => by simp [flattenNeed, hy])
          (fun u' hu' => by cases hu'; exact ⟨Nat.succ_le_succ (Nat.zero_le _), Or.inr (by simp [flattenNeed])⟩) hfl.2
        obtain ⟨K2, k2, s2⟩ := sureLoopG_sem o f u t _ _ tt g1 g' h2 hI2 hF'.2
        obtain ⟨kk, ss⟩ := two_out k1 k2 s1 s2
          (fun y hy => ⟨(hW1.ndr y hy).1, fun e => (hW1.ndr y hy).2.1 (by simp [flattenNeed, e])⟩)
          (fun u' hu' => ⟨(hW1.upr u' hu').1, fun e => (hW1.upr u' hu').2.1 (by simp [flattenNeed, e])⟩) hap
        refine ⟨(K2 ++ K1) ++ [Pole.mov r d],
          k0.seq (kk.mono (fun d' hd' => by
            simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr hd')),
          fun v => ?_⟩
        cases v with
        | atom k => exact SDo.absurd (by
            rw [List.map_append]
            exact (ss (A 0) (A 0)).1.append (PlainOps.cons rfl PlainOps.nil)) (fun m hm => hm.1)
        | cell a b =>
          have hid : [Pole.mov r d].map (renPole u) = [Pole.mov r d] := by
            simp only [List.map_cons, List.map_nil, renPole, hr.2.2, hd.2]
          rw [List.map_append, hid]
          have hrn : r ∉ flattenNeed (Need.pair th tt) := fun e => hr.2.1 (List.mem_cons_of_mem _ e)
          have s3 := SDo.seq ((ss a b).weaken k0.re_le (fun m hm => hm)) (SDo.mov g.re r d (Noun.cell a b))
            (fun m m2 m3 _ h1 hf hA => by
              rw [read_congr ((hA r hr.1).trans (fillNeed_get f _ _ m m2 hf r hrn))]; exact h1)
            (fun m m' hA => hA.put d _)
          refine (s3.weaken (Nat.le_refl _) (fun m hm =>
            ⟨⟨⟨hm.1.2.1, (upOK_both hm.1.1).1⟩, ⟨hm.1.2.2, (upOK_both hm.1.1).2⟩⟩, read_of_get hm.1.1⟩)).congr
            (fun m _ => ?_)
          exact (fill_bothMov f d th tt a b m hdn).symm

end Formalization.SkaModel.RunSpec
