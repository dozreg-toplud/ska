import proofs.Sound.Run.RunConv
import proofs.Sound.Run.RunSpread
import proofs.Sound.Run.RunHold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The product of a soft call in parts, on the hot path and on the cold path

For a call of kind 0 (`%call`) `+soft-emit` writes three blocks that hand on the parts of the product (`Text0`):

* `plain`: the call op with the `%rtl` ops behind it, into new registers `opt` in place of the registers `pros` of the
  product.  `runOps_softCallAt`: the two lists of registers receive the same parts, whatever shape the oracle says.
* `merge`: `[mer movs %hop ~ out]` takes the parts and moves them into `pros` (`runSoft_mergeN`).
* `pes`: the call of the subject version into one register, then `+conv` into the registers `pv`
  (`runOps_pes`): it gives the parts by the shape of the record, or crashes where the product has not the parts, as
  `afterParts` says. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The call ops -/

/-- The call op of `pes` of a call (kind 0), as `+soft-emit` writes it: the subject version of the callee on
the noun in `s`, the product into `d`. -/
def softCallS (c : SoftCall) (s d : Nat) : Pole :=
  match c.key with
  | some k => Pole.csm c.b s d k
  | Option.none => callOpR c.b c.rin Option.none (some s) [] d

theorem renPole_softCallP (u : Nat → Nat) (c : SoftCall) (v : List Nat) (d : Nat) :
    renPole u (softCallP c v d) = softCallP c (v.map u) (u d) := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem renPole_softCallS (u : Nat → Nat) (c : SoftCall) (s d : Nat) :
    renPole u (softCallS c s d) = softCallS c (u s) (u d) := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem execPole_softCallP (O : Oracle σ) (scry : Noun) (st : σ) (c : SoftCall) (v : List Nat) (d : Nat)
    (m : Regs) (tr : Trace) :
    execPole libT O scry st (softCallP c v d) m tr =
      (v.mapM (read · m)).bind fun vs =>
        (O.call st c.b false vs tr scry).bind fun (ton, st') => afterCall st' m tr d ton := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem execPole_softCallS (O : Oracle σ) (scry : Noun) (st : σ) (c : SoftCall) (s d : Nat)
    (m : Regs) (tr : Trace) :
    execPole libT O scry st (softCallS c s d) m tr =
      (read s m).bind fun vs =>
        (O.call st c.b true [vs] tr scry).bind fun (ton, st') => afterCall st' m tr d ton := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem poleRegs_softCallP (c : SoftCall) (v : List Nat) (d : Nat) :
    Opt.poleRegs (softCallP c v d) = d :: v := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem poleRegs_softCallS (c : SoftCall) (s d : Nat) : Opt.poleRegs (softCallS c s d) = [s, d] := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

theorem softCallS_partsOf (c : SoftCall) (s d : Nat) : (softCallS c s d).partsOf = none := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

/-- The ops of the call that receives its product in the registers `l`: `softCallOps` with other registers. -/
def softCallAt (c : SoftCall) (v l : List Nat) : List Pole := softCallP c v (l.headD 0) :: rtls l.tail

theorem softCallOps_at (c : SoftCall) (v : List Nat) : softCallOps c v = softCallAt c v c.pros := rfl

theorem softCallAt_regs {c : SoftCall} {v l : List Nat} (hl : l ≠ []) :
    ∀ p ∈ softCallAt c v l, ∀ x ∈ Opt.poleRegs p, x ∈ l ∨ x ∈ v := by
  intro p hp x hx
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [poleRegs_softCallP] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hx
    · obtain ⟨j, r, hr, rfl⟩ := mem_rtlsFrom _ _ hp
      have : x = r := by simpa [Opt.poleRegs] using hx
      rw [this]
      exact Or.inl (List.mem_cons_of_mem _ hr)

/-! ## 2. The parts into two lists of registers -/

theorem storeParts_cons (r : Nat) (l : List Nat) (v : Noun) (vs : List Noun) (m : Regs) :
    storeParts (r :: l) (v :: vs) m = storeParts l vs (store r v m) := rfl

/-- The stores of `storeParts` agree where the stores in front of it agree. -/
theorem storeParts_point : ∀ (l : List Nat) (vs : List Noun) (m m' : Regs) (x : Nat),
    HoonMap.get m' x = HoonMap.get m x →
    HoonMap.get (storeParts l vs m') x = HoonMap.get (storeParts l vs m) x
  | [], _, _, _, _, h => h
  | _ :: _, [], _, _, _, h => h
  | r :: l, v :: vs, m, m', x, h => by
    rw [storeParts_cons, storeParts_cons]
    refine storeParts_point l vs _ _ x ?_
    show HoonMap.get (HoonMap.put m' r (some v)) x = HoonMap.get (HoonMap.put m r (some v)) x
    rw [HoonMap.get_put, HoonMap.get_put, h]

/-- The registers of `storeParts` hold the parts, when none is twice in the list. -/
theorem storeParts_hold : ∀ (l : List Nat) (vs : List Noun) (m : Regs), l.Nodup → l.length = vs.length →
    l.map (fun k => HoonMap.get (storeParts l vs m) k) = vs.map (fun x => some (some x))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | r :: l, v :: vs, m, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [storeParts_cons, List.map_cons, List.map_cons, storeParts_hold l vs _ h2 (Nat.succ.inj h),
      storeParts_get _ _ _ _ h1]
    show HoonMap.get (HoonMap.put m r (some v)) r :: _ = _
    rw [HoonMap.get_put, ite_eq_left rfl]

/-- The loop of the `%rtl` ops, on two lists of registers of one length. -/
theorem rtlLoop_two (parts : List Noun) : ∀ (ra : List Nat) (i : Nat) (m m1 : Regs) (bod : List Pole),
    rtlLoop parts m (rtlsFrom i ra) = some (m1, bod) →
    ∃ vs, vs.length = ra.length ∧ bod = [] ∧ m1 = storeParts ra vs m ∧
      ∀ (rb : List Nat) (m' : Regs), rb.length = ra.length →
        rtlLoop parts m' (rtlsFrom i rb) = some (storeParts rb vs m', [])
  | [], i, m, m1, bod, h => by
    have h' : some (m, ([] : List Pole)) = some (m1, bod) := h
    cases h'
    refine ⟨[], rfl, rfl, rfl, fun rb m' hl => ?_⟩
    rw [List.length_eq_zero_iff.1 hl]; rfl
  | r :: ra, i, m, m1, bod, h => by
    have h' : (parts[i]?).bind (fun v => rtlLoop parts (store r v m) (rtlsFrom (i + 1) ra)) = some (m1, bod) := h
    obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨vs, e1, e2, e3, e4⟩ := rtlLoop_two parts ra (i + 1) _ _ _ h2
    refine ⟨v :: vs, by simp [e1], e2, e3, fun rb m' hl => ?_⟩
    cases rb with
    | nil => cases hl
    | cons q rb =>
      show (parts[i]?).bind (fun v => rtlLoop parts (store q v m') (rtlsFrom (i + 1) rb)) = _
      rw [hv, Option.bind_some, e4 rb _ (Nat.succ.inj hl)]
      rfl

/-- An `%rtl` op that no call took is no op. -/
theorem runOps_rtl_none (O : Oracle σ) (scry : Noun) (st : σ) (m : Regs) (tr : Trace) (i r : Nat) (l : List Pole) :
    runOps O scry st m tr (Pole.rtl i r :: l) = none := by
  rw [runOps_cons]
  simp [execPole, localPole]

/-- **Behind a call, on two lists of registers of one length**: where the ops of the first list run, both lists
receive the same parts. -/
theorem takeCall_two {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} (sap : Rets) (w : Noun) (a : Nat)
    (ra : List Nat) (m : Regs) {r : Tone × Regs × Trace × σ}
    (h : ((takeCall sap a (store a w m) (rtls ra)).bind fun y => runOps O scry st y.1 tr y.2) = some r) :
    ∃ vs, vs.length = (a :: ra).length ∧ r = (Tone.zero (A 0), storeParts (a :: ra) vs m, tr, st) ∧
      ∀ (b : Nat) (rb : List Nat) (m' : Regs), rb.length = ra.length →
        takeCall sap b (store b w m') (rtls rb) = some (storeParts (b :: rb) vs m', []) := by
  cases sap with
  | one =>
    have h' : runOps O scry st (store a w m) tr (rtls ra) = some r := h
    cases ra with
    | cons q ra =>
      have h2 : runOps O scry st (store a w m) tr (Pole.rtl 1 q :: rtlsFrom 2 ra) = some r := h'
      rw [runOps_rtl_none] at h2; cases h2
    | nil =>
      have h2 : runOps O scry st (store a w m) tr [] = some r := h'
      rw [runOps_nil] at h2
      cases h2
      refine ⟨[w], rfl, rfl, fun b rb m' hl => ?_⟩
      rw [List.length_eq_zero_iff.1 hl]; rfl
  | pair p q =>
    obtain ⟨⟨m1, bod⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    simp only [takeCall] at h1
    rw [show read a (store a w m) = some w from read_put _ _ _, Option.bind_some] at h1
    obtain ⟨parts, hp, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨v, hv, h1⟩ := Option.bind_eq_some_iff.1 h1
    rw [store_store] at h1
    obtain ⟨vs, e1, e2, e3, e4⟩ := rtlLoop_two parts ra 1 _ _ _ h1
    subst e2; subst e3
    simp only [runOps_nil] at h2
    cases h2
    refine ⟨v :: vs, by simp [e1], rfl, fun b rb m' hl => ?_⟩
    simp only [takeCall]
    rw [show read b (store b w m') = some w from read_put _ _ _, Option.bind_some, hp, Option.bind_some, hv,
      Option.bind_some, store_store]
    exact e4 rb _ hl

/-- What `takeParts` does behind the call op: `takeCall` at one shape, the same for all registers. -/
theorem takeParts_softCallP (R : Bell → Option Rets) (c : SoftCall) (v : List Nat) :
    ∃ sap, ∀ (d : Nat) (m : Regs) (bod : List Pole), takeParts R (softCallP c v d) m bod = takeCall sap d m bod := by
  unfold softCallP
  cases c.key with
  | some k => exact ⟨Rets.one, fun _ _ _ => rfl⟩
  | none => cases c.rin <;> exact ⟨(R c.b).getD Rets.one, fun _ _ _ => rfl⟩

/-- **The call that receives in the registers `pa`, and the same call that receives in `pb`** (as many registers), on
two stores that agree on the arguments: the same outcome, and on a product both lists receive the same parts. -/
theorem runOps_softCallAt {O : Oracle σ} {scry : Noun} {st : σ} {m m' : Regs} {tr : Trace} {c : SoftCall}
    {v pa pb : List Nat} (hpa : pa ≠ []) (hl : pb.length = pa.length)
    (hv : v.mapM (read · m') = v.mapM (read · m)) {r : Tone × Regs × Trace × σ}
    (h : runOps O scry st m tr (softCallAt c v pa) = some r) :
    (∃ vs st1, vs.length = pa.length ∧ r = (Tone.zero (A 0), storeParts pa vs m, tr, st1) ∧
      runOps O scry st m' tr (softCallAt c v pb) = some (Tone.zero (A 0), storeParts pb vs m', tr, st1)) ∨
    (∃ ton st1, (∀ x, ton ≠ Tone.zero x) ∧ r = (ton, m, tr, st1) ∧
      runOps O scry st m' tr (softCallAt c v pb) = some (ton, m', tr, st1)) := by
  cases pa with
  | nil => exact absurd rfl hpa
  | cons a ra =>
  cases pb with
  | nil => cases hl
  | cons b rb =>
    have hl' : rb.length = ra.length := Nat.succ.inj hl
    have h' : runOps O scry st m tr (softCallP c v a :: rtls ra) = some r := h
    rw [runOps_cons, execPole_softCallP] at h'
    show (∃ vs st1, _ ∧ _ ∧ runOps O scry st m' tr (softCallP c v b :: rtls rb) = _) ∨
      (∃ ton st1, _ ∧ _ ∧ runOps O scry st m' tr (softCallP c v b :: rtls rb) = _)
    rw [runOps_cons, execPole_softCallP, hv]
    cases hs : v.mapM (read · m) with
    | none => rw [hs] at h'; cases h'
    | some xs =>
      rw [hs] at h'
      simp only [Option.bind_some] at h' ⊢
      cases hc : O.call st c.b false xs tr scry with
      | none => rw [hc] at h'; cases h'
      | some y =>
        obtain ⟨ton, st1⟩ := y
        rw [hc] at h'
        cases ton with
        | one x =>
          have e : some (Tone.one x, m, tr, st1) = some r := h'
          cases e
          exact Or.inr ⟨_, st1, fun x h => (by cases h), rfl, rfl⟩
        | two x =>
          have e : some (Tone.two x, m, tr, st1) = some r := h'
          cases e
          exact Or.inr ⟨_, st1, fun x h => (by cases h), rfl, rfl⟩
        | zero w =>
          obtain ⟨sap, hs⟩ := takeParts_softCallP (O.rets st1) c v
          have h2 : ((takeParts (O.rets st1) (softCallP c v a) (store a w m) (rtls ra)).bind fun y =>
              runOps O scry st1 y.1 tr y.2) = some r := h'
          rw [hs] at h2
          obtain ⟨vs, e1, e2, e3⟩ := takeCall_two sap w a ra m h2
          refine Or.inl ⟨vs, st1, e1, e2, ?_⟩
          show ((takeParts (O.rets st1) (softCallP c v b) (store b w m') (rtls rb)).bind fun y =>
              runOps O scry st1 y.1 tr y.2) = _
          rw [hs, e3 b rb m' hl', Option.bind_some, runOps_nil]

/-! ## 3. The block `merge` -/

/-- The parameters of a block receive the parts that the arguments hold. -/
theorem evalPassLoop_parts : ∀ (as mer : List Nat) (vs : List Noun) (m : Regs), mer.length = as.length →
    (∀ x ∈ as, x ∉ mer) → as.map (fun k => HoonMap.get m k) = vs.map (fun x => some (some x)) →
    evalPassLoop (as.map some) mer m = some (storeParts mer vs m)
  | [], [], [], m, _, _, _ => rfl
  | [], [], _ :: _, _, _, _, h => by cases h
  | [], _ :: _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, h, _, _ => by cases h
  | _ :: _, _ :: _, [], _, _, _, h => by cases h
  | a :: as, d :: mer, v :: vs, m, hl, ha, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, evalPassLoop, move, h.1, Option.map_some, Option.bind_some]
    rw [evalPassLoop_parts as mer vs _ (Nat.succ.inj hl)
      (fun x hx hx' => ha x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hx')) ?_]
    · rfl
    · rw [← h.2]
      refine List.map_congr_left (fun x hx => ?_)
      rw [HoonMap.get_put, ite_eq_right (fun e => ha x (List.mem_cons_of_mem _ hx) (by rw [e]; exact List.mem_cons_self))]

/-- The moves of `merge`: the registers `ds` receive the parts that the registers `mer` hold. -/
theorem runOps_movsOf (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) :
    ∀ (mer ds : List Nat) (movs : List Pole) (vs : List Noun) (m : Regs), movsOf mer ds = some movs →
    mer.length = ds.length → (∀ x ∈ mer, x ∉ ds) →
    mer.map (fun k => HoonMap.get m k) = vs.map (fun x => some (some x)) →
    runOps O scry st m tr movs = some (Tone.zero (A 0), storeParts ds vs m, tr, st)
  | [], [], movs, [], m, h, _, _, _ => by
    rw [movsOf] at h; cases h; exact runOps_nil O scry st m tr
  | [], [], _, _ :: _, _, _, _, _, h => by cases h
  | [], _ :: _, _, _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, _, _, h, _, _ => by cases h
  | _ :: _, _ :: _, _, [], _, _, _, _, h => by cases h
  | a :: mer, d :: ds, movs, v :: vs, m, h, hl, ha, hg => by
    rw [movsOf] at h
    obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.map_cons, List.cons.injEq] at hg
    rw [runOps_cons_plain O scry st m tr rfl]
    simp only [execPole, localPole, move, hg.1, Option.map_some, Option.bind_some]
    rw [runOps_movsOf O scry st tr mer ds l vs _ h1 (Nat.succ.inj hl)
      (fun x hx hx' => ha x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hx')) ?_]
    · rfl
    · rw [← hg.2]
      refine List.map_congr_left (fun x hx => ?_)
      rw [HoonMap.get_put, ite_eq_right (fun e => ha x (List.mem_cons_of_mem _ hx) (by rw [e]; exact List.mem_cons_self))]

/-- **The block `merge`**: `[mer movs %hop t]` entered with the registers `as`, which hold the parts `vs`: the
registers `mer` and then `ds` receive the parts. -/
theorem runSoft_mergeN {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat}
    {as mer ds : List Nat} {movs : List Pole} {t : Jmp} (hb : HoonMap.get bl x = some ⟨mer, movs, Termin.hop t⟩)
    (hX : X.Inert x) (hrq : rq.filter (·.o == x) = []) (hm : movsOf mer ds = some movs)
    (h1 : mer.length = as.length) (h2 : mer.length = ds.length) (hn : mer.Nodup) (ha : ∀ y ∈ as, y ∉ mer)
    (hd : ∀ y ∈ mer, y ∉ ds) (st : σ) {m : Regs} (tr : Trace) {vs : List Noun}
    (hg : as.map (fun k => HoonMap.get m k) = vs.map (fun x => some (some x))) :
    runSoft O bl X rq scry st m tr ⟨as.map some, x⟩ =
      runSoft O bl X rq scry st (storeParts ds vs (storeParts mer vs m)) tr t := by
  have hlv : mer.length = vs.length := by
    have := congrArg List.length hg
    simp only [List.length_map] at this
    omega
  have hp : evalPass (as.map some) mer m = some (storeParts mer vs m) := by
    unfold evalPass
    rw [ite_eq_left ?_]
    · exact evalPassLoop_parts as mer vs m h1 ha hg
    · rw [List.all_eq_true]
      intro a hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simpa using ha y hy
  have e : stepX O scry X ⟨mer, movs, Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨as.map some, x⟩ =
      some (.inr (st, storeParts ds vs (storeParts mer vs m), tr, t)) := by
    rw [stepX_inert hX]
    refine (congrArg (fun l => blockStep O scry ⟨mer, movs, Termin.hop t⟩ l st m tr ⟨as.map some, x⟩)
      hrq).trans ?_
    rw [blockStep_rest]
    simp [hp, blockRest, runOps_movsOf O scry st tr mer ds movs vs _ hm h2 hd (storeParts_hold mer vs m hn hlv),
      finStep]
  rw [runSoft_eq]
  change (HoonMap.get bl x).bind _ = _
  rw [hb]
  simp only [Option.bind_some]
  show (stepX O scry X ⟨mer, movs, Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨as.map some, x⟩).bind _ = _
  rw [e]
  rfl

/-! ## 4. The text -/

/-- **The registers of `+soft-emit` at kind 0**, from the counter `r` on: `opt`, `mer` and `pv` are one new register
for each part of the product, `r + 2 * n` (`n` parts) holds the product of the subject version whole; `movs` are the
moves of `merge`, and `kon` the ops of `+conv`, which leaves the counter at `R`. -/
structure Text0 (e : SoftCall) (r R : Nat) (opt mer pv : List Nat) (movs kon : List Pole) : Prop where
  optE : opt = List.range' r e.ret.size
  merE : mer = List.range' (r + e.ret.size) e.ret.size
  pvE : pv = List.range' (r + 2 * e.ret.size + 1) e.ret.size
  movsE : movsOf mer e.pros = some movs
  convE : ∃ g g' : Gen TM, conv (r + 2 * e.ret.size) e.ret pv g = some (kon, g') ∧
    g.re = r + 3 * e.ret.size + 1 ∧ g'.re = R

namespace Text0

variable {e : SoftCall} {r R : Nat} {opt mer pv : List Nat} {movs kon : List Pole}

theorem size_pos (_ : Text0 e r R opt mer pv movs kon) : 0 < e.ret.size := rets_size_pos _

theorem optM (T : Text0 e r R opt mer pv movs kon) {x : Nat} (h : x ∈ opt) : r ≤ x ∧ x < r + e.ret.size := by
  rw [T.optE, List.mem_range'_1] at h; exact h

theorem merM (T : Text0 e r R opt mer pv movs kon) {x : Nat} (h : x ∈ mer) :
    r + e.ret.size ≤ x ∧ x < r + 2 * e.ret.size := by
  rw [T.merE, List.mem_range'_1] at h; omega

theorem pvM (T : Text0 e r R opt mer pv movs kon) {x : Nat} (h : x ∈ pv) :
    r + 2 * e.ret.size + 1 ≤ x ∧ x < r + 3 * e.ret.size + 1 := by
  rw [T.pvE, List.mem_range'_1] at h; omega

theorem optL (T : Text0 e r R opt mer pv movs kon) : opt.length = e.ret.size := by rw [T.optE, List.length_range']

theorem merL (T : Text0 e r R opt mer pv movs kon) : mer.length = e.ret.size := by rw [T.merE, List.length_range']

theorem pvL (T : Text0 e r R opt mer pv movs kon) : pv.length = e.ret.size := by rw [T.pvE, List.length_range']

theorem optN (T : Text0 e r R opt mer pv movs kon) : opt.Nodup := by rw [T.optE]; exact List.nodup_range'

theorem merN (T : Text0 e r R opt mer pv movs kon) : mer.Nodup := by rw [T.merE]; exact List.nodup_range'

theorem optne (T : Text0 e r R opt mer pv movs kon) : opt ≠ [] := by
  intro h
  have h1 := T.optL
  have h2 := T.size_pos
  rw [h] at h1
  simp only [List.length_nil] at h1
  omega

theorem le (T : Text0 e r R opt mer pv movs kon) : r + 3 * e.ret.size + 1 ≤ R := by
  obtain ⟨g, g', h, h1, h2⟩ := T.convE
  have := (conv_regs _ _ _ _ _ _ h).2.1
  omega

/-- The registers of the ops of `+conv` are new. -/
theorem konM (T : Text0 e r R opt mer pv movs kon) {p : Pole} (hp : p ∈ kon) {x : Nat} (hx : x ∈ Opt.poleRegs p) :
    r + 2 * e.ret.size ≤ x ∧ x < R := by
  obtain ⟨g, g', h, h1, h2⟩ := T.convE
  have hl := T.le
  rcases ((conv_regs _ _ _ _ _ _ h).2.2 p hp).2.2 x hx with rfl | h3 | ⟨h3, h4⟩
  · omega
  · have := T.pvM h3; omega
  · omega

theorem movsM (T : Text0 e r R opt mer pv movs kon) {p : Pole} (hp : p ∈ movs) {x : Nat} (hx : x ∈ Opt.poleRegs p) :
    x ∈ mer ∨ x ∈ e.pros := by
  have go : ∀ (as bs : List Nat) (l : List Pole), movsOf as bs = some l →
      ∀ p ∈ l, ∀ x ∈ Opt.poleRegs p, x ∈ as ∨ x ∈ bs := by
    intro as
    induction as with
    | nil => intro bs l h p hp; rw [movsOf] at h; cases h; cases hp
    | cons a as ih =>
      intro bs l h p hp x hx
      cases bs with
      | nil => rw [movsOf] at h; cases h
      | cons b bs =>
        rw [movsOf] at h
        obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inl List.mem_cons_self
          · exact Or.inr List.mem_cons_self
        · rcases ih bs l' h1 p hp x hx with h2 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h2)
          · exact Or.inr (List.mem_cons_of_mem _ h2)
  exact go _ _ _ T.movsE p hp x hx

end Text0

/-- **The ops of `pes`**, on a subject `S` in the register `s`: what `afterParts` says of the callee's answer, with the
parts in the registers `pv` and the old registers as they were. -/
theorem runOps_pes {O : Oracle σ} {scry : Noun} {st st1 : σ} {m : Regs} {tr : Trace} {e : SoftCall} {r R s : Nat}
    {opt mer pv : List Nat} {movs kon : List Pole} (T : Text0 e r R opt mer pv movs kon) {S : Noun} {ton : Tone}
    (hS : read s m = some S) (hc : O.call st e.b true [S] tr scry = some (ton, st1)) :
    (∃ p vs m', ton = Tone.zero p ∧ e.ret.parts p = some vs ∧
      runOps O scry st m tr (softCallS e s (r + 2 * e.ret.size) :: kon) = some (Tone.zero (A 0), m', tr, st1) ∧
      pv.map (fun k => HoonMap.get m' k) = vs.map (fun x => some (some x)) ∧
      ∀ x, x < r → HoonMap.get m' x = HoonMap.get m x) ∨
    (∃ p m', ton = Tone.zero p ∧ e.ret.parts p = none ∧
      runOps O scry st m tr (softCallS e s (r + 2 * e.ret.size) :: kon) = some (Tone.two tr, m', tr, st1)) ∨
    ((∀ p, ton ≠ Tone.zero p) ∧
      runOps O scry st m tr (softCallS e s (r + 2 * e.ret.size) :: kon) = some (ton, m, tr, st1)) := by
  obtain ⟨g, g', h, h1, h2⟩ := T.convE
  rw [runOps_cons_plain O scry st m tr (softCallS_partsOf _ _ _), execPole_softCallS, hS]
  simp only [Option.bind_some, hc]
  cases ton with
  | one b => exact Or.inr (Or.inr ⟨fun p h => (by cases h), rfl⟩)
  | two b => exact Or.inr (Or.inr ⟨fun p h => (by cases h), rfl⟩)
  | zero p =>
    simp only [afterCall]
    rcases conv_run O scry st1 tr e.ret (r + 2 * e.ret.size) pv g g' kon (store (r + 2 * e.ret.size) p m) p h
        (by omega) (fun x hx => by have := T.pvM hx; omega) (by rw [T.pvE]; exact List.nodup_range') T.pvL
        (read_put _ _ _) with
      ⟨vs, m', hp, hr, hg, hk⟩ | ⟨hp, m', hr⟩
    · refine Or.inl ⟨p, vs, m', rfl, hp, hr, hg, fun x hx => ?_⟩
      rw [hk x (by omega) (fun hx' => by have := T.pvM hx'; omega)]
      show HoonMap.get (HoonMap.put m _ (some p)) x = _
      rw [HoonMap.get_put, ite_eq_right (by omega)]
    · exact Or.inr (Or.inl ⟨p, m', rfl, hp, hr⟩)

/-- A block whose registers `u` leaves alone is as it was. -/
theorem renBlob_id (u : Nat → Nat) (b : Blob) (h1 : ∀ x ∈ b.par, u x = x)
    (h2 : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, u x = x) {t : Jmp} (hf : b.fin = Termin.hop t)
    (h3 : ∀ x ∈ t.args.filterMap id, u x = x) : renBlob u b = b := by
  obtain ⟨par, body, fin⟩ := b
  simp only at hf h1 h2
  subst hf
  obtain ⟨args, th⟩ := t
  have e3 : args.map (Option.map u) = args := by
    refine (List.map_congr_left (fun a ha => ?_)).trans (List.map_id _)
    cases a with
    | none => rfl
    | some x =>
      have := h3 x (List.mem_filterMap.2 ⟨some x, ha, rfl⟩)
      simp [this]
  show (⟨par.map u, body.map (renPole u), Termin.hop ⟨args.map (Option.map u), th⟩⟩ : Blob) = _
  rw [map_fix h1, e3, (List.map_congr_left (fun p hp => renPole_id u p (h2 p hp))).trans (List.map_id _)]

theorem args_some (l : List Nat) : (l.map some).filterMap id = l := by
  rw [List.filterMap_map]
  exact List.filterMap_some

end Formalization.SkaModel.RunSpec
