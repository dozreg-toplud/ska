import lemmas.Compiler.CompSccLoopSt

/-! # One step of the sweep `+roll` of `+compile-scc-in`, and the sweep (README Gaps 21.11, item 5)

The gate of one sweep step (`csfSwGate`, on the sample `[b st m c]` and the trap core
`LoopP.core`) against `sweepStep`, part by part:

* `sw_any_body`: the test of `+any:in`, `(gte (~(gut by chg.st) k 0) u.r)`;
* `sw_dirty`: `dirty` (`+get:by` of `ran.st`, then `+any:in` over `(~(get ju kids) b)`);
* `sw_free`: `free`, `?~  l=(~(get by ran.st) b)  &  (gte ned.st u.l)`;
* `sw_mem`: the call of `member` with `keep` `!free` (the hypothesis `MemGate`);
* `sw_nee`: `nee`, the need of the member's entry of `map-local` before and after (`MlAt`);
* `sw_st`: the new `st` (`ned`, `+put:by` of `ran` and of `chg`);
* `csSw_gate`: the gate, against `sweepStep` under `StN`, `R` and `MlRead R`;
* `sw_roll`: the `+roll` over `order`, against `sweep`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {N : Type} [DecidableEq N]

/-- The subject of the gate body of one sweep step: the gate, the sample `[b st m c]`, the trap
core. -/
def csSwG (p : LoopP) (CNT ST0 ML0 CA0 b ST ML CA : Noun) : Noun :=
  C csfSwGate (C (C b (C ST (C ML CA))) (p.core CNT ST0 ML0 CA0))

theorem tickOpt_cases (o : Option Nat) : tickOpt o = A 0 ∨ ∃ v, tickOpt o = C (A 0) v := by
  cases o <;> simp [tickOpt]

/-- **The test of `+any:in` in `dirty`**: `(gte (~(gut by chg.st) k 0) u.r)`. -/
theorem sw_any_body (p : LoopP) (CNT ST0 ML0 CA0 b ML CA ANY TK ND RAN CHG : Noun) (r : Nat)
    (f : Noun → Option Nat) (hchg : TickMap f CHG) (k : Noun) :
    nock (C swAnyBody (C k (C (C (A 0) (A r))
        (csSwG p CNT ST0 ML0 CA0 b (C ANY (C TK (C ND (C RAN CHG)))) ML CA)))) swAnyBody
      = some (loob (decide (r ≤ (f k).getD 0))) := by
  have hL := compK_layer2
  have hL1 := compK_layer1
  have hgte := gte_gate layer1 arith_layer1.2.2.2.1 ((f k).getD 0) r
  have hc : FallIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  have hv : nock (C by.gut.battery (C (C k (A 0)) (C by.battery (C CHG layer2)))) by.gut.battery
      = some (A ((f k).getD 0)) := by
    have hg := tickMap_get hchg k
    rcases e : f k with _ | t <;> rw [e] at hg <;> simp only [tickOpt] at hg
    · simpa using gut_gate layer2 hc k (A 0) CHG (A 0) hg (Or.inl rfl)
    · simpa using gut_gate layer2 hc k (A 0) CHG _ hg (Or.inr ⟨_, rfl⟩)
  unfold csSwG LoopP.core csfCore LoopP.subj
  generalize compK = KC at hL hL1 ⊢
  simp [nock_exec, swAnyBody, hL, hL1, gte.arm_at, gte_arm, hgte, by.arm_at, by_arm,
    by.gut.arm_at, gut_arm, hv]

theorem any_congr_mem {l l' : List Noun} (g : Noun → Bool) (h : ∀ k, k ∈ l ↔ k ∈ l') :
    l.any g = l'.any g := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hg⟩ => ⟨x, (h x).1 hx, hg⟩, fun ⟨x, hx, hg⟩ => ⟨x, (h x).2 hx, hg⟩⟩

/-- **`dirty`**: `?~  r=(~(get by ran.st) b)  &`, then `+any:in` over `(~(get ju kids) b)`. -/
theorem sw_dirty (c : Cfg Noun N) (p : LoopP) (hkids : KidsN c p.KIDS)
    (CNT ST0 ML0 CA0 : Noun) (st : St Noun N) (b ST ML CA : Noun) (hb : b ∈ c.scc)
    (hst : StN st ST) :
    nock (csSwG p CNT ST0 ML0 CA0 b ST ML CA) csfSwDirty = some (loob (dirty c st b)) := by
  obtain ⟨RAN, CHG, rfl, hran, hchg⟩ := hst
  obtain ⟨out, hout, htree, hmem⟩ := hkids b hb
  have hL := compK_layer2
  have hget := get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b RAN _
    (tickMap_get hran b)
  have hju := ju_get_gate layer2 juIn_layer2 ju.battery b p.KIDS out hout
  rw [csfSwDirty_eq]
  rcases e : st.ran b with _ | r
  · rw [e] at hget
    have hd : dirty c st b = true := by simp [dirty, e]
    rw [hd]
    unfold csSwG LoopP.core csfCore LoopP.subj at *
    generalize compK = KC at hL ⊢
    simp [nock_exec, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, hget, tickOpt, loob]
  · rw [e] at hget
    have hany := any_in_gate_on in.battery layer2 swAnyBody (C (C (A 1) (A 0)) (C (A 0) (A 0)))
      (C (C (A 0) (A r)) (csSwG p CNT ST0 ML0 CA0 b (C (loob st.any) (C (A st.tick) (C (A st.ned) (C RAN CHG)))) ML CA))
      (fun k => decide (r ≤ (st.chg k).getD 0)) (unUnit out) htree
      (fun x _ => sw_any_body p CNT ST0 ML0 CA0 b ML CA _ _ _ RAN CHG r st.chg hchg x)
    have hd : dirty c st b = (preorder (unUnit out)).any (fun k => decide (r ≤ (st.chg k).getD 0)) := by
      simp only [dirty, e]; exact (any_congr_mem _ hmem).symm
    rw [hd]
    unfold csSwG LoopP.core csfCore LoopP.subj at *
    generalize compK = KC at hL hany ⊢
    simp [nock_exec, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, hget, tickOpt,
      in.arm_at, in_arm, in.any.arm_at, any_in_arm, ju.arm_at, ju_arm, ju.get.arm_at, ju_get_arm,
      hju, hany]

/-- **`free`**: `?~  l=(~(get by ran.st) b)  &  (gte ned.st u.l)`, on the subject
`[t dirty gate]`. -/
theorem sw_free (p : LoopP) (CNT ST0 ML0 CA0 : Noun) (st : St Noun N) (b ST ML CA D T : Noun)
    (hst : StN st ST) :
    nock (C T (C D (csSwG p CNT ST0 ML0 CA0 b ST ML CA))) csfSwFree = some (loob (free st b)) := by
  obtain ⟨RAN, CHG, rfl, hran, hchg⟩ := hst
  have hL := compK_layer2
  have hL1 := compK_layer1
  have hget := get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b RAN _
    (tickMap_get hran b)
  rcases e : st.ran b with _ | l
  · rw [e] at hget
    have hd : free st b = true := by simp [free, e]
    rw [hd]
    unfold csSwG LoopP.core csfCore LoopP.subj at *
    generalize compK = KC at hL hL1 ⊢
    simp [nock_exec, csfSwFree, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, hget, tickOpt, loob]
  · rw [e] at hget
    have hgte := gte_gate layer1 arith_layer1.2.2.2.1 st.ned l
    have hd : free st b = decide (l ≤ st.ned) := by simp [free, e]
    rw [hd]
    unfold csSwG LoopP.core csfCore LoopP.subj at *
    generalize compK = KC at hL hL1 ⊢
    simp [nock_exec, csfSwFree, hL, hL1, by.arm_at, by_arm, by.get.arm_at, get_arm, hget, tickOpt,
      gte.arm_at, gte_arm, hgte]

/-- **The call of `member`** on `[b %must !free m top c]`, on the subject `[free t dirty gate]`. -/
theorem sw_mem (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (p : LoopP) (top : Noun → N)
    {Dp : St Noun N → Prop} (hm : ∀ keep, MemGateAt Dp c R p.ctx top p.TOP Mode.must (A 0x7473756d) keep)
    (CNT ST0 ML0 CA0 : Noun) (st : St Noun N) (b ST ML CA D T : Noun) (fr : Bool) (hb : b ∈ c.scc)
    (hR : R st.ml st.sure ML CA) (hD : Dp st) :
    ∃ ML' CA', nock (C (loob fr) (C T (C D (csSwG p CNT ST0 ML0 CA0 b ST ML CA)))) csfSwMem
        = some (C (loob (member c top b Mode.must (!fr) st).1) (C ML' CA')) ∧
      R (member c top b Mode.must (!fr) st).2.ml (member c top b Mode.must (!fr) st).2.sure ML' CA' := by
  obtain ⟨ML', CA', hcall, hR'⟩ := hm (!fr) st b ML CA hb hD hR
  refine ⟨ML', CA', ?_, hR'⟩
  unfold memSam at hcall
  unfold csSwG LoopP.core csfCore LoopP.subj LoopP.mg at *
  cases fr <;> simp [nock_exec, csfSwMem, loob] at hcall ⊢ <;> exact hcall

/-- **`nee`**: `?~  s=(~(get by m) b)  &  !=(need.u.s need:(~(got by ray.r) b))`, on the subject
`[r free t dirty gate]`: `m` the `map-local` of the sample, `ray.r` the one the member gave. -/
theorem sw_nee (p : LoopP) (CNT ST0 ML0 CA0 b ST ML CA D T F CH ML' CA' : Noun) (enc : N → Noun)
    (henc : ∀ a b, enc a = enc b → a = b) (st : St Noun N) (ml' : Noun → Option N) (q : N)
    (hq : ml' b = some q) (h0 : MlAt enc (st.ml b) b ML) (h1 : MlAt enc (ml' b) b ML') :
    nock (C (C CH (C ML' CA')) (C F (C T (C D (csSwG p CNT ST0 ML0 CA0 b ST ML CA))))) csfSwNee
      = some (loob (nee st ml' b)) := by
  have hL := compK_layer2
  have hgc : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  rw [hq] at h1
  obtain ⟨t1, h1⟩ := h1
  have hgot := got_gate layer2 hgc b ML' _ h1
  unfold nee
  rcases e : st.ml b with _ | n
  · rw [e] at h0
    have hget := get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b ML _ h0
    unfold csSwG LoopP.core csfCore LoopP.subj at *
    generalize compK = KC at hL ⊢
    simp [nock_exec, csfSwNee, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, hget, loob]
  · rw [e] at h0
    obtain ⟨t0, h0⟩ := h0
    have hget := get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b ML _ h0
    have hne : (ml' b != some n) = !decide (enc n = enc q) := by
      rw [hq]
      by_cases e : n = q
      · subst e; simp
      · have : enc n ≠ enc q := fun h => e (henc _ _ h)
        have e' : q ≠ n := fun h => e h.symm
        simp [this, e']
    simp only [hne]
    unfold csSwG LoopP.core csfCore LoopP.subj at *
    generalize compK = KC at hL ⊢
    by_cases e : enc n = enc q
    · simp [nock_exec, csfSwNee, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, hget,
        by.got.arm_at, got_arm, hgot, e, loob]
    · simp [nock_exec, csfSwNee, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, hget,
        by.got.arm_at, got_arm, hgot, e, loob]

/-- **The new `st`**: `[& t ?:(nee t ned.st) (~(put by ran.st) b t) ?:(chg.r (~(put by chg.st) b
t) chg.st)]`, on the subject `[nee r free t dirty gate]`. -/
theorem sw_st (p : LoopP) (CNT ST0 ML0 CA0 b ML CA D F ML' CA' ANY TK RAN CHG : Noun)
    (ran chg : Noun → Option Nat) (hran : TickMap ran RAN) (hchg : TickMap chg CHG) (t ned : Nat)
    (ch ne : Bool) :
    ∃ RAN' CHG', nock (C (loob ne) (C (C (loob ch) (C ML' CA')) (C F (C (A t) (C D
        (csSwG p CNT ST0 ML0 CA0 b (C ANY (C TK (C (A ned) (C RAN CHG)))) ML CA)))))) csfSwSt
        = some (C (A 0) (C (A t) (C (A (if ne then t else ned)) (C RAN' CHG')))) ∧
      TickMap (upd ran b (some t)) RAN' ∧ TickMap (if ch then upd chg b (some t) else chg) CHG' := by
  obtain ⟨RAN', hp1, hran'⟩ := tickMap_put hran b t
  obtain ⟨CHG1, hp2, hchg1⟩ := tickMap_put hchg b t
  have hg1 := put_gate layer2 gorIn_morIn_layer2 b (A t) RAN RAN' hp1
  have hg2 := put_gate layer2 gorIn_morIn_layer2 b (A t) CHG CHG1 hp2
  have hL := compK_layer2
  unfold csSwG LoopP.core csfCore LoopP.subj
  generalize compK = KC at hL ⊢
  cases ch
  · refine ⟨RAN', CHG, ?_, hran', by simpa using hchg⟩
    cases ne <;> simp [nock_exec, csfSwSt, hL, by.arm_at, by_arm, by.put.arm_at, put_arm, hg1, loob]
  · refine ⟨RAN', CHG1, ?_, hran', by simpa using hchg1⟩
    cases ne <;>
      simp [nock_exec, csfSwSt, hL, by.arm_at, by_arm, by.put.arm_at, put_arm, hg1, hg2, loob]

theorem member_ran (c : Cfg Noun N) (top : Noun → N) (b : Noun) (m : Mode) (keep : Bool)
    (st : St Noun N) : (member c top b m keep st).2.ran = st.ran := rfl

theorem member_chg (c : Cfg Noun N) (top : Noun → N) (b : Noun) (m : Mode) (keep : Bool)
    (st : St Noun N) : (member c top b m keep st).2.chg = st.chg := rfl

/-- **One sweep step**: the gate on `[b st m c]` and the trap core returns the nouns of
`sweepStep c top st b`. -/
theorem csSw_gate (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (p : LoopP) (top : Noun → N)
    {Dp : St Noun N → Prop} (hm : ∀ keep, MemGateAt Dp c R p.ctx top p.TOP Mode.must (A 0x7473756d) keep)
    (hkids : KidsN c p.KIDS) (hrd : MlRead R)
    (CNT ST0 ML0 CA0 : Noun) (st : St Noun N) (b ST ML CA : Noun) (hb : b ∈ c.scc)
    (hst : StN st ST) (hR : R st.ml st.sure ML CA) (hD : Dp st) :
    ∃ ST' ML' CA', nock (C csfSwGate (C (C b (C ST (C ML CA))) (p.core CNT ST0 ML0 CA0))) csfSwGate
        = some (C ST' (C ML' CA')) ∧ StN (sweepStep c top st b) ST' ∧
      R (sweepStep c top st b).ml (sweepStep c top st b).sure ML' CA' := by
  have hd := sw_dirty c p hkids CNT ST0 ML0 CA0 st b ST ML CA hb hst
  unfold csSwG at hd
  have hgate : ∀ X, nock X csfSwGate =
      nock X (C (A 8) (C csfSwDirty (C (A 6) (C (C (A 0) (A 2)) (C csfSwYes csfSwNo))))) :=
    fun X => by rw [csfSwGate_eq]
  have lt : loob true = A 0 := rfl
  have lf : loob false = A 1 := rfl
  by_cases hdy : dirty c st b = true
  · rw [hdy] at hd
    obtain ⟨enc, henc, hread⟩ := hrd
    have hfr := sw_free p CNT ST0 ML0 CA0 st b ST ML CA (A 0) (A (st.tick + 1)) hst
    obtain ⟨RAN, CHG, rfl, hran, hchg⟩ := hst
    obtain ⟨ML', CA', hmem, hR'⟩ := sw_mem c R p top hm CNT ST0 ML0 CA0 st b
      (C (loob st.any) (C (A st.tick) (C (A st.ned) (C RAN CHG)))) ML CA (A 0) (A (st.tick + 1))
      (free st b) hb hR hD
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (member_ml_some c top b Mode.must (!free st b) st).1
    have hnee := sw_nee p CNT ST0 ML0 CA0 b
      (C (loob st.any) (C (A st.tick) (C (A st.ned) (C RAN CHG)))) ML CA (A 0) (A (st.tick + 1))
      (loob (free st b)) (loob (member c top b Mode.must (!free st b) st).1) ML' CA' enc henc
      st (member c top b Mode.must (!free st b) st).2.ml q hq (hread _ _ _ _ hR b)
      (hread _ _ _ _ hR' b)
    obtain ⟨RAN', CHG', hst', hran', hchg'⟩ := sw_st p CNT ST0 ML0 CA0 b ML CA (A 0)
      (loob (free st b)) ML' CA' (loob st.any) (A st.tick) RAN CHG st.ran st.chg hran hchg
      (st.tick + 1) st.ned (member c top b Mode.must (!free st b) st).1
      (nee st (member c top b Mode.must (!free st b) st).2.ml b)
    have e1 : (sweepStep c top st b).any = true := by unfold sweepStep; rw [if_pos hdy]
    have e2 : (sweepStep c top st b).tick = st.tick + 1 := by unfold sweepStep; rw [if_pos hdy]
    have e3 : (sweepStep c top st b).ran = upd st.ran b (some (st.tick + 1)) := by
      unfold sweepStep; rw [if_pos hdy]; rfl
    have e4 : (sweepStep c top st b).chg =
        (if (member c top b Mode.must (!free st b) st).1
          then upd st.chg b (some (st.tick + 1)) else st.chg) := by
      unfold sweepStep; rw [if_pos hdy]; rfl
    have e5 : (sweepStep c top st b).ml =
        (member c top b Mode.must (!free st b) st).2.ml := by
      unfold sweepStep; rw [if_pos hdy]
    have e6 : (sweepStep c top st b).sure =
        (member c top b Mode.must (!free st b) st).2.sure := by
      unfold sweepStep; rw [if_pos hdy]
    have e7 : (sweepStep c top st b).ned =
        (if nee st (member c top b Mode.must (!free st b) st).2.ml b then st.tick + 1 else st.ned) := by
      unfold sweepStep; rw [if_pos hdy]
    refine ⟨C (A 0) (C (A (st.tick + 1)) (C (A (sweepStep c top st b).ned) (C RAN' CHG'))), ML', CA',
      ?_, ?_, ?_⟩
    · rw [hgate, e7]
      unfold csSwG at hfr hmem hnee hst'
      obtain ⟨x, y, hxy⟩ : ∃ x y, csfSwSt = C x y := ⟨_, _, rfl⟩
      rw [hxy] at hst'
      simp [nock_exec, csfSwYes, csfSwOut, lt, hd, hfr, hmem, hnee, hxy, hst']
    · refine ⟨RAN', CHG', ?_, ?_, ?_⟩
      · simp [e1, e2, loob]
      · rw [e3]; exact hran'
      · rw [e4]; exact hchg'
    · rw [e5, e6]; exact hR'
  · have hdf : dirty c st b = false := by simpa using hdy
    rw [hdf] at hd
    have hs : sweepStep c top st b = st := by unfold sweepStep; rw [if_neg hdy]
    rw [hs]
    refine ⟨ST, ML, CA, ?_, hst, hR⟩
    rw [hgate]
    generalize csfSwDirty = DF at hd ⊢
    generalize csfSwYes = YF
    simp [nock_exec, csfSwNo, lf, hd]

/-- The sweep `+roll` from a state: the fold of the gate of one step over a list of members. -/
theorem sw_fold (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (p : LoopP) (top : Noun → N)
    {Dp : St Noun N → Prop} (hm : ∀ keep, MemGateAt Dp c R p.ctx top p.TOP Mode.must (A 0x7473756d) keep)
    (hkids : KidsN c p.KIDS) (hrd : MlRead R) (CNT ST0 ML0 CA0 : Noun) :
    ∀ (l : List Noun), (∀ b ∈ l, b ∈ c.scc) → ∀ (st : St Noun N) (ST ML CA : Noun),
      StN st ST → R st.ml st.sure ML CA →
      (∀ pre post, l = pre ++ post → Dp (pre.foldl (sweepStep c top) st)) →
      ∃ ST' ML' CA', l.foldlM (fun acc x => nock (C csfSwGate (C (C x acc)
            (p.core CNT ST0 ML0 CA0))) csfSwGate) (C ST (C ML CA)) = some (C ST' (C ML' CA')) ∧
        StN (l.foldl (sweepStep c top) st) ST' ∧
        R (l.foldl (sweepStep c top) st).ml (l.foldl (sweepStep c top) st).sure ML' CA' := by
  intro l
  induction l with
  | nil => intro _ st ST ML CA hst hR _; exact ⟨ST, ML, CA, rfl, hst, hR⟩
  | cons b l ih =>
    intro hl st ST ML CA hst hR hDl
    obtain ⟨ST1, ML1, CA1, h1, hst1, hR1⟩ :=
      csSw_gate c R p top hm hkids hrd CNT ST0 ML0 CA0 st b ST ML CA (hl b (by simp)) hst hR (hDl [] (b :: l) rfl)
    obtain ⟨ST', ML', CA', h2, hst', hR'⟩ :=
      ih (fun x hx => hl x (by simp [hx])) _ ST1 ML1 CA1 hst1 hR1
        (fun pre post e => hDl (b :: pre) post (by rw [e]; rfl))
    refine ⟨ST', ML', CA', ?_, hst', hR'⟩
    simp only [List.foldlM_cons, h1]
    exact h2

/-- **The sweep**: `csfSwRoll` on the trap core returns the nouns of `sweep c top st`. -/
theorem sw_roll (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (p : LoopP) (top : Noun → N)
    {Dp : St Noun N → Prop} (hm : ∀ keep, MemGateAt Dp c R p.ctx top p.TOP Mode.must (A 0x7473756d) keep)
    (hkids : KidsN c p.KIDS) (hrd : MlRead R)
    (hord : p.ORD = listN c.order) (hsub : ∀ b ∈ c.order, b ∈ c.scc)
    (CNT : Noun) (st : St Noun N) (ST ML CA : Noun) (hst : StN st ST) (hR : R st.ml st.sure ML CA)
    (hD : ∀ pre post, c.order = pre ++ post → Dp (pre.foldl (sweepStep c top) st)) :
    ∃ ST' ML' CA', nock (p.core CNT ST ML CA) csfSwRoll = some (C ST' (C ML' CA')) ∧
      StN (sweep c top st) ST' ∧ R (sweep c top st).ml (sweep c top st).sure ML' CA' := by
  obtain ⟨ST', ML', CA', hf, hst', hR'⟩ :=
    sw_fold c R p top hm hkids hrd CNT ST ML CA c.order hsub st ST ML CA hst hR hD
  refine ⟨ST', ML', CA', ?_, hst', hR'⟩
  have hL := compK_layer2
  have hbb := bell_bunt
  have hr := roll_gate_M layer2 csfSwGate bellBunt (C ST (C ML CA)) (p.core CNT ST ML CA)
    (fun x acc => nock (C csfSwGate (C (C x acc) (p.core CNT ST ML CA))) csfSwGate) c.order
    (fun _ _ _ => rfl)
  rw [hf] at hr
  rw [csfSwRoll_eq]
  generalize csfSwGate = GF at hr ⊢
  unfold LoopP.core csfCore LoopP.subj at *
  rw [hord] at hr ⊢
  generalize compK = KC at hL hbb hr ⊢
  unfold bellBuntF at hbb
  simp only [nock_exec] at hbb
  simp [nock_exec, hL, roll.arm_at, roll_arm, csfSwBunt, hbb, hr]

end Compiler
end Formalization
