import proofs.Sound.Run.RunSoftEmitTail

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+conv` and the block that answers a tail call by the shape of the product

1. The registers of a shape (`regsN_spec`).
2. `conv_regs`, `conv_run`: the ops of `+conv` take the noun of a register apart into the registers of the parts, and
   crash with the trace there on a noun that has not the parts of the shape.
3. `softBack_ans`: the block that `+soft-emit` makes for the subject version of a tail call (`softBack`) answers as
   `fitRet` says (`BackAns`), at the shape `~` (the jump) and at a pair (the call, `+conv`, `%dox`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The registers of a shape -/

/-- The loop of `+rets-regs`: the next `n` registers, in order. -/
theorem regsN_spec : ∀ (n : Nat) (g g' : Gen TM) (l : List Nat), regsN n g = some (l, g') →
    g' = { g with re := g.re + n } ∧ l = List.range' g.re n
  | 0, g, g', l, h => by
    have e : some (([] : List Nat), g) = some (l, g') := h
    cases e
    exact ⟨rfl, rfl⟩
  | n + 1, g, g', l, h => by
    rw [regsN] at h
    obtain ⟨r, g1, h1, ha⟩ := bindC_some h
    obtain ⟨rest, g2, h2, hb⟩ := bindC_some ha
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h1
    cases e1
    have e : some (g.re :: rest, g2) = some (l, g') := hb
    cases e
    obtain ⟨e2, e3⟩ := regsN_spec n _ _ _ h2
    subst e2; subst e3
    refine ⟨?_, by simp [List.range'_succ]⟩
    show ({ g with re := g.re + 1 + n } : Gen TM) = { g with re := g.re + (n + 1) }
    rw [Nat.add_assoc, Nat.add_comm 1 n]

/-! ## 2. `+conv` -/

/-- **`+conv` writes `re-gen` only**; its ops are no calls, and a register of them is that of the noun, one of the
registers of the parts, or new; a register that they write is no register of the noun's. -/
theorem conv_regs : ∀ (ret : Rets) (r : Nat) (v : List Nat) (g g' : Gen TM) (ops : List Pole),
    conv r ret v g = some (ops, g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      ∀ p ∈ ops, p.partsOf = none ∧ p.isRtl = false ∧
        ∀ x ∈ Opt.poleRegs p, x = r ∨ x ∈ v ∨ (g.re ≤ x ∧ x < g'.re)
  | Rets.one, r, [], g, g', ops, h => by
    have h' : (none : Option (List Pole × Gen TM)) = some (ops, g') := by rw [← h, Comp.conv]
    cases h'
  | Rets.one, r, x :: v, g, g', ops, h => by
    have h' : some ([Pole.mov r x], g) = some (ops, g') := by rw [← h, Comp.conv]; rfl
    cases h'
    refine ⟨rfl, Nat.le_refl _, fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]
    refine ⟨rfl, rfl, fun y hy => ?_⟩
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl List.mem_cons_self)
  | Rets.pair p q, r, v, g, g', ops, h => by
    rw [Comp.conv] at h
    obtain ⟨hh, g1, h1, ha⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (hh, g1) := h1
    cases e1
    obtain ⟨tt, g2, h2, hb⟩ := bindC_some ha
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (tt, g2) := h2
    cases e2
    obtain ⟨op, g3, h3, hc⟩ := bindC_some hb
    obtain ⟨oq, g4, h4, hd⟩ := bindC_some hc
    have e : some (Pole.cel r :: Pole.hed r g.re :: Pole.tal r (g.re + 1) :: (op ++ oq), g4) = some (ops, g') := hd
    cases e
    obtain ⟨a1, a2, a3⟩ := conv_regs p _ _ _ _ _ h3
    obtain ⟨b1, b2, b3⟩ := conv_regs q _ _ _ _ _ h4
    have a2' : g.re + 1 + 1 ≤ g3.re := a2
    refine ⟨by rw [b1, a1], by omega, fun o ho => ?_⟩
    simp only [List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | rfl | rfl | ho | ho
    · refine ⟨rfl, rfl, fun x hx => ?_⟩
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inl hx
    · refine ⟨rfl, rfl, fun x hx => ?_⟩
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨Nat.le_refl _, by omega⟩)
    · refine ⟨rfl, rfl, fun x hx => ?_⟩
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · obtain ⟨c1, c2, c3⟩ := a3 o ho
      refine ⟨c1, c2, fun x hx => ?_⟩
      rcases c3 x hx with rfl | h | ⟨h5, h6⟩
      · exact Or.inr (Or.inr ⟨Nat.le_refl _, by omega⟩)
      · exact Or.inr (Or.inl (List.mem_of_mem_take h))
      · have h5' : g.re + 1 + 1 ≤ x := h5
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · obtain ⟨c1, c2, c3⟩ := b3 o ho
      refine ⟨c1, c2, fun x hx => ?_⟩
      rcases c3 x hx with rfl | h | ⟨h5, h6⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl (List.mem_of_mem_drop h))
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- **What `+conv` does**: on the noun `w` in the register `r`, the registers `v` receive the parts of `w` by the
shape, in order, and no other old register changes; where `w` has not the parts, the ops crash with the trace
there. -/
theorem conv_run (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) :
    ∀ (ret : Rets) (r : Nat) (v : List Nat) (g g' : Gen TM) (ops : List Pole) (m : Regs) (w : Noun),
    conv r ret v g = some (ops, g') → r < g.re → (∀ x ∈ v, x < g.re) → v.Nodup → v.length = ret.size →
    read r m = some w →
    (∃ vs m', ret.parts w = some vs ∧ runOps O scry st m tr ops = some (Tone.zero (A 0), m', tr, st) ∧
      v.map (fun k => HoonMap.get m' k) = vs.map (fun x => some (some x)) ∧
      ∀ x, x < g.re → x ∉ v → HoonMap.get m' x = HoonMap.get m x) ∨
    (ret.parts w = none ∧ ∃ m', runOps O scry st m tr ops = some (Tone.two tr, m', tr, st))
  | Rets.one, r, [], g, g', ops, m, w, h, _, _, _, _, _ => by
    have h' : (none : Option (List Pole × Gen TM)) = some (ops, g') := by rw [← h, Comp.conv]
    cases h'
  | Rets.one, r, x :: v, g, g', ops, m, w, h, _, _, _, hl, hr => by
    have h' : some ([Pole.mov r x], g) = some (ops, g') := by rw [← h, Comp.conv]; rfl
    cases h'
    have hv : v = [] := by
      have : v.length + 1 = 1 := hl
      exact List.length_eq_zero_iff.1 (by omega)
    subst hv
    refine Or.inl ⟨[w], HoonMap.put m x (some w), rfl, ?_, ?_, fun y _ hy => ?_⟩
    · rw [runOps_cons_plain O scry st m tr rfl]
      simp [execPole, localPole, move, get_of_read hr, runOps_nil]
    · simp [HoonMap.get_put]
    · rw [HoonMap.get_put, ite_eq_right (fun e => hy (by rw [e]; exact List.mem_cons_self))]
  | Rets.pair p q, r, v, g, g', ops, m, w, h, hrg, hvg, hnd, hl, hr => by
    rw [Comp.conv] at h
    obtain ⟨hh, g1, h1, ha⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (hh, g1) := h1
    cases e1
    obtain ⟨tt, g2, h2, hb⟩ := bindC_some ha
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (tt, g2) := h2
    cases e2
    obtain ⟨op, g3, h3, hc⟩ := bindC_some hb
    obtain ⟨oq, g4, h4, hd⟩ := bindC_some hc
    have e : some (Pole.cel r :: Pole.hed r g.re :: Pole.tal r (g.re + 1) :: (op ++ oq), g4) = some (ops, g') := hd
    cases e
    obtain ⟨a1, a2, a3⟩ := conv_regs p _ _ _ _ _ h3
    obtain ⟨_, _, b3⟩ := conv_regs q _ _ _ _ _ h4
    have a2' : g.re + 1 + 1 ≤ g3.re := a2
    have hl' : v.length = p.size + q.size := hl
    cases w with
    | atom a =>
      refine Or.inr ⟨rfl, m, ?_⟩
      rw [runOps_cons_plain O scry st m tr rfl]
      simp [execPole, localPole, hr]
    | cell a b =>
      have hnt := (List.take_append_drop p.size v).symm ▸ hnd
      rw [List.nodup_append] at hnt
      obtain ⟨n1, n2, n3⟩ := hnt
      have hrh : r ≠ g.re := by omega
      have hrt : r ≠ g.re + 1 := by omega
      let m1 : Regs := HoonMap.put (HoonMap.put m g.re (some a)) (g.re + 1) (some b)
      have em1 : ∀ x, x < g.re → HoonMap.get m1 x = HoonMap.get m x := fun x hx => by
        show HoonMap.get (HoonMap.put (HoonMap.put m g.re (some a)) (g.re + 1) (some b)) x = _
        rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]
      have hgo : ∀ rest, runOps O scry st m tr
          (Pole.cel r :: Pole.hed r g.re :: Pole.tal r (g.re + 1) :: rest) = runOps O scry st m1 tr rest := fun rest => by
        rw [runOps_cons_plain O scry st m tr rfl]
        simp only [execPole, localPole, hr, Option.bind_some, Option.map_some]
        rw [runOps_cons_plain O scry st m tr rfl]
        simp only [execPole, localPole, hr, Option.bind_some, Option.map_some]
        rw [runOps_cons_plain O scry st _ tr rfl]
        have hr2 : read r (store g.re a m) = some (Noun.cell a b) := by
          show read r (HoonMap.put m g.re (some a)) = _
          rw [read_put_ne _ _ _ _ hrh]; exact hr
        simp only [execPole, localPole, hr2, Option.bind_some, Option.map_some]
        rfl
      have hrA : read g.re m1 = some a := by
        show read g.re (HoonMap.put (HoonMap.put m g.re (some a)) (g.re + 1) (some b)) = _
        rw [read_put_ne _ _ _ _ (by omega), read_put]
      have hrB : read (g.re + 1) m1 = some b := read_put _ _ _
      have hq0 : rtlHead oq = false := by
        cases oq with
        | nil => rfl
        | cons o os => exact (b3 o List.mem_cons_self).2.1
      rw [hgo, runOps_append O scry op hq0]
      rcases conv_run O scry st tr p _ _ _ _ _ m1 a h3 (show g.re < g.re + 1 + 1 by omega)
          (fun x hx => Nat.lt_of_lt_of_le (hvg x (List.mem_of_mem_take hx)) (show g.re ≤ g.re + 1 + 1 by omega)) n1
          (by rw [List.length_take]; omega) hrA with
        ⟨va, m2, hpa, r1, hva, k1⟩ | ⟨hpa, m2, r1⟩
      · have hrB2 : read (g.re + 1) m2 = some b := by
          rw [← hrB]
          refine read_congr (k1 _ (show g.re + 1 < g.re + 1 + 1 by omega) (fun hx => ?_))
          have := hvg _ (List.mem_of_mem_take hx); omega
        rw [r1]
        simp only [Option.bind_some]
        rcases conv_run O scry st tr q _ _ _ _ _ m2 b h4 (show g.re + 1 < g3.re by omega)
            (fun x hx => by have := hvg x (List.mem_of_mem_drop hx); omega) n2
            (by rw [List.length_drop]; omega) hrB2 with
          ⟨vb, m3, hpb, r2, hvb, k2⟩ | ⟨hpb, m3, r2⟩
        · refine Or.inl ⟨va ++ vb, m3, by simp [Rets.parts, hpa, hpb], r2, ?_, fun x hx hxv => ?_⟩
          · have e0 : v.map (fun k => HoonMap.get m3 k) =
                (v.take p.size).map (fun k => HoonMap.get m3 k) ++ (v.drop p.size).map (fun k => HoonMap.get m3 k) := by
              rw [← List.map_append, List.take_append_drop]
            rw [e0, hvb, List.map_append, ← hva]
            congr 1
            refine List.map_congr_left (fun x hx => k2 x ?_ (fun hx2 => n3 x hx x hx2 rfl))
            have := hvg x (List.mem_of_mem_take hx); omega
          · rw [k2 x (by omega) (fun h => hxv (List.mem_of_mem_drop h)),
              k1 x (show x < g.re + 1 + 1 by omega) (fun h => hxv (List.mem_of_mem_take h)), em1 x hx]
        · exact Or.inr ⟨by simp [Rets.parts, hpa, hpb], m3, r2⟩
      · refine Or.inr ⟨by simp [Rets.parts, hpa], m2, ?_⟩
        rw [r1]; rfl

/-! ## 3. The block of the subject version of a tail call -/

/-- `+emit` where the blocks are not dropped: the block is put at the next label. -/
theorem emitC_at {g g' : Gen TM} {b : Blob} {o : Nat} (hd : g.drop = false)
    (h : (emit b : CM TM Nat) g = some (o, g')) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  have h2 := emit_eq ⟨g, HoonMap.empty, HoonMap.empty⟩ b hd
  unfold liftS at h2
  rw [h] at h2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨e1, e2⟩ := h2
  exact ⟨e1, congrArg GenSf.g e2⟩

/-- **The block `bP` answers a tail call by the shape `mine`**: entered with the subject in the register `rub`, it
gives what `fitRet` says of the callee's answer, wherever it stands without a hook and a request (its registers
renamed by `u`). -/
def BackAns (O : Oracle σ) (scry : Noun) (mine : Rets) (b : Bell) (u : Nat → Nat) (rub : Nat) (bP : Blob) : Prop :=
  ∀ (bl : TM Blob) (X : Hook σ) (rq : List Req) (l : Nat), HoonMap.get bl l = some (renBlob u bP) → X.Inert l →
    rq.filter (·.o == l) = [] → ∀ (st : σ) (m : Regs) (tr : Trace) (S : Noun), read (u rub) m = some S →
      runSoft O bl X rq scry st m tr ⟨[], l⟩ = (O.call st b true [S] tr scry).map (fitRet mine tr)

/-- **The text of `softBack` in front of no ops**: a new block without a parameter and without a target, whose
registers are `rub` and new ones, that answers by the shape (`BackAns`). -/
theorem softBack_ans {mine : Rets} {b : Bell} {rin : Option Ring} {rub : Nat} {g gp : Gen TM} {pes : Nat}
    (h : softBack mine [] b rin rub g = some (pes, gp)) (hd : g.drop = false) (hrub : rub < g.re)
    {u : Nat → Nat} (hu : ∀ y, g.re ≤ y → u y = y) :
    ∃ (bP : Blob) (re : Nat), g.re ≤ re ∧ pes = g.bo ∧
      gp = { g with re := re, bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo bP } ∧
      bP.par = [] ∧ finTargets bP.fin = [] ∧
      (∀ x ∈ bP.body.flatMap Opt.poleRegs ++ Opt.finRegs bP.fin, x < re) ∧
      ∀ (O : Oracle σ) (scry : Noun), BackAns O scry mine b u rub bP := by
  unfold softBack at h
  cases mine with
  | one =>
    obtain ⟨e1, e2⟩ := emitC_at hd h
    refine ⟨⟨[], [], jumpOpR b rin (some rub) []⟩, g.re, Nat.le_refl _, e1, ?_, rfl, ?_, fun x hx => ?_, ?_⟩
    · rw [e2]; cases rin <;> rfl
    · cases rin <;> rfl
    · have : x = rub := by cases rin <;> simpa [jumpOpR, Opt.finRegs] using hx
      omega
    · intro O scry bl X rq l hb hX hrq st m tr S hS
      have hb' : HoonMap.get bl l = some ⟨[], [], jumpOpR b rin (some (u rub)) []⟩ := by
        rw [hb]; cases rin <;> rfl
      rw [runSoft_jumpS hb' hX hrq st tr hS]
      cases O.call st b true [S] tr scry <;> rfl
  | pair p q =>
    obtain ⟨w, ga, h1, k1⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (w, ga) := h1
    cases e1
    obtain ⟨v, gb, h2, k2⟩ := bindC_some k1
    obtain ⟨e2, ev⟩ := regsN_spec _ _ _ _ h2
    obtain ⟨y0, gc, h3, k3⟩ := bindC_some k2
    have e3 : gb = gc := by
      cases v with
      | nil => cases h3
      | cons x xs => cases h3; rfl
    rw [e3] at e2 h2
    obtain ⟨ops, gd, h4, h5⟩ := bindC_some k3
    obtain ⟨c1, c2, c3⟩ := conv_regs _ _ _ _ _ _ h4
    have hdd : gd.drop = false := by rw [c1, e2]; exact hd
    obtain ⟨e5, e6⟩ := emitC_at hdd h5
    have hbre : gc.re = g.re + 1 + (Rets.pair p q).size := by rw [e2]
    have ev' : v = List.range' (g.re + 1) (Rets.pair p q).size := ev
    have hvm : ∀ x ∈ v, g.re + 1 ≤ x ∧ x < gc.re := fun x hx => by
      rw [ev', List.mem_range'_1] at hx; rw [hbre]; exact hx
    have hopr : ∀ o ∈ ops, ∀ x ∈ Opt.poleRegs o, g.re ≤ x ∧ x < gd.re := fun o ho x hx => by
      rcases (c3 o ho).2.2 x hx with rfl | h | ⟨h6, h7⟩
      · exact ⟨Nat.le_refl _, by omega⟩
      · have := hvm x h; omega
      · omega
    let op : Pole := match rin with
      | Option.none => Pole.csl b rub g.re
      | some u => Pole.csf b rub g.re u
    refine ⟨⟨[], op :: ops, Termin.dox v (Rets.pair p q)⟩, gd.re, by omega, ?_, ?_, rfl, rfl, fun x hx => ?_, ?_⟩
    · rw [e5, c1, e2]
    · have e7 : gd = { g with re := gd.re } := c1.trans (by rw [e2])
      rw [e6]
      cases rin <;> exact congrArg (fun z : Gen TM => ({ z with
        bo := z.bo + 1
        blocks := HoonMap.put z.blocks z.bo (Blob.mk [] (op :: ops) (Termin.dox v (Rets.pair p q))) } : Gen TM)) e7
    · simp only [List.flatMap_cons, List.mem_append, List.mem_flatMap] at hx
      rcases hx with (hx | ⟨o, ho, hx⟩) | hx
      · have : x = rub ∨ x = g.re := by cases rin <;> simpa [op, Opt.poleRegs] using hx
        omega
      · exact (hopr o ho x hx).2
      · have := hvm x (by simpa [Opt.finRegs] using hx); omega
    · intro O scry bl X rq l hb hX hrq st m tr S hS
      have hren : ops.map (renPole u) = ops := by
        refine (List.map_congr_left (fun o ho => ?_)).trans (List.map_id _)
        exact renPole_id u o (fun x hx => hu x (hopr o ho x hx).1)
      have hrv : v.map u = v :=
        (List.map_congr_left (fun x hx => hu x (by have := (hvm x hx).1; omega))).trans (List.map_id _)
      have hb' : HoonMap.get bl l = some ⟨[], renPole u op :: ops, Termin.dox v (Rets.pair p q)⟩ := by
        rw [hb]
        show some (⟨[], renPole u op :: ops.map (renPole u), Termin.dox (v.map u) (Rets.pair p q)⟩ : Blob) = _
        rw [hren, hrv]
      rw [runSoft_plain hb' rfl hX hrq]
      have hop : execPole libT O scry st (renPole u op) m tr =
          (O.call st b true [S] tr scry).bind fun x => afterCall x.2 m tr g.re x.1 := by
        have hw : u g.re = g.re := hu _ (Nat.le_refl _)
        cases rin <;> simp [op, renPole, execPole, hS, hw]
      have hpo : (renPole u op).partsOf = none := by cases rin <;> rfl
      simp only [blockRest, List.foldlM_nil, pure]
      rw [runOps_cons_plain O scry st m tr hpo, hop]
      cases hc : O.call st b true [S] tr scry with
      | none => rfl
      | some x =>
        obtain ⟨t, st1⟩ := x
        cases t with
        | one y => rfl
        | two y => rfl
        | zero y =>
          simp only [Option.bind_some, afterCall, Option.map_some]
          rcases conv_run O scry st1 tr (Rets.pair p q) g.re v _ _ _ (store g.re y m) y h4 (by omega)
              (fun x hx => (hvm x hx).2) (by rw [ev']; exact List.nodup_range') (by rw [ev', List.length_range'])
              (read_put _ _ _) with
            ⟨vs, m', hp, hrun, hget, _⟩ | ⟨hp, m', hrun⟩
          · rw [hrun, fitRet_some hp]
            simp only [Option.bind_some, finStep, mapM_read_of_get _ _ _ hget, box_parts hp]
            rfl
          · rw [hrun, fitRet_none hp]
            rfl

end Formalization.SkaModel.RunSpec
