import proofs.Sound.Run.RunCallN
import proofs.Sound.Run.RunCallVw
import proofs.Sound.Run.RunVwTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The first call block at `mono` `&` when the callee returns its product in parts

A function of its whole subject takes the product of a call whole.  Where the callee returns in the parts of a shape
`ret`, the block `opt` receives the parts in new registers (`+rets-regs`, `rtls`) and conses them (`+whole-of`), and
the register of the last cons goes to `merge`.

* section 1: the registers of `+rets-regs` and the ops of `+whole-of` (`ConsOK`);
* section 2: the ops of the block `opt` (`OptOps`), all that the laws of the blocks read of them;
* section 3: the view across the blocks (`Total.tryN_vwP`: `Total.tryN_vw` of `RunVwTry.lean` with a list of ops in
  the block `opt`). -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The registers of the parts, and the conses -/

/-- `+rets-regs` makes the next registers, one for each part. -/
theorem regsN_eq : ∀ (n : Nat) (g : Gen TM), regsN n g = some (List.range' g.re n, { g with re := g.re + n })
  | 0, _ => rfl
  | n + 1, g => by
    have h := regsN_eq n { g with re := g.re + 1 }
    show ((regsN n { g with re := g.re + 1 }).bind fun x => some (g.re :: x.1, x.2)) = _
    rw [h]
    simp only [Option.bind_some, List.range'_succ]
    rw [Nat.add_assoc, Nat.add_comm 1 n]

/-- The destinations of a list of ops. -/
abbrev dstsOf (K : List Pole) : List Nat := K.filterMap Opt.aliasDst

/-- **What `+whole-of` gives** for the registers `v` of the parts of a product of the shape `ret`: conses `kon` into
registers from `lo` up to `hi`, each of registers of the parts or of earlier conses, and the register `d` of the
product.  Run with the parts of `u` in `v`, they leave `u` in `d` and change no register below `lo`. -/
structure ConsOK (v : List Nat) (lo hi : Nat) (ret : Rets) (kon : List Pole) (d : Nat) : Prop where
  cons : ∀ p ∈ kon, ∃ a b e, p = Pole.con a b e
  dst : ∀ x ∈ dstsOf kon, lo ≤ x ∧ x < hi
  nodup : (dstsOf kon).Nodup
  regs : ∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, x ∈ v ∨ x ∈ dstsOf kon
  reads : ∀ i op, kon[i]? = some op → ∀ x ∈ Opt.aliasReads op, x ∈ v ∨ x ∈ dstsOf (kon.take i)
  d_def : d ∈ v ∨ d ∈ dstsOf kon
  run : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (m : Regs) (tr : Trace) (u : Noun) (us : List Noun),
    ret.parts u = some us → v.mapM (fun r => read r m) = some us →
    ∃ m', runOps O scry st m tr kon = some (Tone.zero (A 0), m', tr, st) ∧ read d m' = some u ∧
      ∀ x, x < lo → HoonMap.get m' x = HoonMap.get m x

theorem rtlHead_cons {K : List Pole} (h : ∀ p ∈ K, ∃ a b e, p = Pole.con a b e) : rtlHead K = false := by
  cases K with
  | nil => rfl
  | cons p K => obtain ⟨a, b, e, rfl⟩ := h p List.mem_cons_self; rfl

theorem mapM_take_drop {α β : Type} {f : α → Option β} : ∀ (v : List α) (us : List β) (n : Nat),
    v.mapM f = some us → (v.take n).mapM f = some (us.take n) ∧ (v.drop n).mapM f = some (us.drop n)
  | [], us, n, h => by
    simp at h; subst h; simp
  | a :: v, us, 0, h => ⟨by simp, by simpa using h⟩
  | a :: v, us, n + 1, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hv : v.mapM f with
      | none => rw [ha, hv] at h; cases h
      | some xs =>
        rw [ha, hv] at h
        have h' : some (x :: xs) = some us := h
        cases h'
        obtain ⟨h1, h2⟩ := mapM_take_drop v xs n hv
        refine ⟨?_, h2⟩
        show ((a :: v.take n).mapM f) = some (x :: xs.take n)
        rw [List.mapM_cons, ha, h1]; rfl

/-- **`+whole-of`.** -/
theorem wholeOf_ok : ∀ (ret : Rets) (v : List Nat) (g g' : Gen TM) (kon : List Pole) (d : Nat), v.length = ret.size →
    (∀ x ∈ v, x < g.re) → wholeOf ret v g = some ((kon, d), g') →
    ∃ k, g' = { g with re := g.re + k } ∧ ConsOK v g.re (g.re + k) ret kon d
  | Rets.one, v, g, g', kon, d, hl, hv, h => by
    cases v with
    | nil => cases hl
    | cons r v =>
      have hn : v = [] := List.length_eq_zero_iff.1 (Nat.succ.inj hl)
      subst hn
      have h' : some ((([] : List Pole), r), g) = some ((kon, d), g') := h
      cases h'
      refine ⟨0, rfl, fun p hp => (by cases hp), fun x hx => (by cases hx), List.nodup_nil, fun p hp => (by cases hp),
        fun i op h => (by simp at h), Or.inl List.mem_cons_self, fun O scry st m tr u us hu hr => ?_⟩
      have h1 : some [u] = some us := by cases u <;> exact hu
      cases h1
      refine ⟨m, runOps_nil O scry st m tr, ?_, fun _ _ => rfl⟩
      have hr' : ((read d m).bind fun y => some [y]) = some [u] := by simpa [List.mapM_cons] using hr
      obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 hr'
      cases e; exact hy
  | Rets.pair p q, v, g, g', kon, d, hl, hv, h => by
    have h0 : ((wholeOf p (v.take p.size) g).bind fun x => (wholeOf q (v.drop p.size) x.2).bind fun y =>
        some ((x.1.1 ++ y.1.1 ++ [Pole.con x.1.2 y.1.2 y.2.re], y.2.re), { y.2 with re := y.2.re + 1 })) =
        some ((kon, d), g') := h
    obtain ⟨⟨⟨op, dp⟩, g1⟩, h1, h0⟩ := Option.bind_eq_some_iff.1 h0
    obtain ⟨⟨⟨oq, dq⟩, g2⟩, h2, h0⟩ := Option.bind_eq_some_iff.1 h0
    cases h0
    have hl' : v.length = p.size + q.size := hl
    obtain ⟨k1, rfl, C1⟩ := wholeOf_ok p _ g g1 op dp (by rw [List.length_take, hl']; omega)
      (fun x hx => hv x (List.mem_of_mem_take hx)) h1
    obtain ⟨k2, rfl, C2⟩ := wholeOf_ok q _ _ g2 oq dq (by rw [List.length_drop, hl']; omega)
      (fun x hx => Nat.lt_of_lt_of_le (hv x (List.mem_of_mem_drop hx)) (Nat.le_add_right _ _)) h2
    have C2d : ∀ x ∈ dstsOf oq, g.re + k1 ≤ x ∧ x < g.re + k1 + k2 := C2.dst
    have dpl : dp < g.re + k1 := by
      rcases C1.d_def with h | h
      · exact Nat.lt_of_lt_of_le (hv _ (List.mem_of_mem_take h)) (Nat.le_add_right _ _)
      · exact (C1.dst _ h).2
    have dql : dq < g.re + k1 + k2 := by
      rcases C2.d_def with h | h
      · have := hv _ (List.mem_of_mem_drop h); omega
      · exact (C2d _ h).2
    have eD : dstsOf (op ++ oq ++ [Pole.con dp dq (g.re + k1 + k2)]) = dstsOf op ++ dstsOf oq ++ [g.re + k1 + k2] := by
      simp [dstsOf, List.filterMap_append, Opt.aliasDst]
    refine ⟨k1 + k2 + 1, by simp only [Nat.add_assoc], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (List.mem_append.1 hx).elim (C1.cons x) (C2.cons x)
      · exact ⟨_, _, _, List.mem_singleton.1 hx⟩
    · intro x hx
      rw [eD] at hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · have := C1.dst x hx; omega
        · have := C2d x hx; omega
      · have := List.mem_singleton.1 hx; omega
    · rw [eD]
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨C1.nodup, C2.nodup, fun a ha b hb e => ?_⟩, by simp,
        fun a ha b hb e => ?_⟩
      · have := C1.dst a ha; have := C2d b hb; omega
      · rw [List.mem_singleton.1 hb] at e
        rcases List.mem_append.1 ha with ha | ha
        · have := C1.dst a ha; omega
        · have := C2d a ha; omega
    · intro y hy x hx
      rw [eD]
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · rcases C1.regs y hy x hx with h | h
          · exact Or.inl (List.mem_of_mem_take h)
          · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h))
        · rcases C2.regs y hy x hx with h | h
          · exact Or.inl (List.mem_of_mem_drop h)
          · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h))
      · rw [List.mem_singleton.1 hy] at hx
        have hx' : x = dp ∨ x = dq ∨ x = g.re + k1 + k2 := by
          simp [Opt.poleRegs] at hx; omega
        rcases hx' with rfl | rfl | rfl
        · exact C1.d_def.imp List.mem_of_mem_take (fun h => List.mem_append_left _ (List.mem_append_left _ h))
        · exact C2.d_def.imp List.mem_of_mem_drop (fun h => List.mem_append_left _ (List.mem_append_right _ h))
        · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
    · intro i x hix y hy
      rcases Nat.lt_or_ge i op.length with hi | hi
      · rw [List.append_assoc, List.getElem?_append_left hi] at hix
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi)]
        exact (C1.reads i x hix y hy).imp List.mem_of_mem_take id
      · rcases Nat.lt_or_ge (i - op.length) oq.length with hi2 | hi2
        · rw [List.append_assoc, List.getElem?_append_right hi, List.getElem?_append_left hi2] at hix
          have e : (op ++ oq ++ [Pole.con dp dq (g.re + k1 + k2)]).take i = op ++ oq.take (i - op.length) := by
            rw [List.append_assoc, List.take_append, List.take_of_length_le hi,
              List.take_append_of_le_length (Nat.le_of_lt hi2)]
          rw [e]
          rcases C2.reads _ x hix y hy with h | h
          · exact Or.inl (List.mem_of_mem_drop h)
          · refine Or.inr ?_
            show y ∈ List.filterMap _ _
            rw [List.filterMap_append]
            exact List.mem_append_right _ h
        · have hil : i = (op ++ oq).length := by
            have h3 : i < (op ++ oq ++ [Pole.con dp dq (g.re + k1 + k2)]).length := by
              rw [List.getElem?_eq_some_iff] at hix; exact hix.1
            simp only [List.length_append, List.length_singleton] at h3 ⊢
            omega
          subst hil
          have e : x = Pole.con dp dq (g.re + k1 + k2) := by simpa using hix.symm
          rw [e] at hy
          rw [List.take_left']
          · have hy' : y = dp ∨ y = dq := by
              have h3 : y ∈ [dp, dq, g.re + k1 + k2].erase (g.re + k1 + k2) ∨
                  y ∈ [g.re + k1 + k2, dp, dq].erase (g.re + k1 + k2) := by
                first
                  | exact Or.inl hy
                  | exact Or.inr hy
              rcases h3 with h3 | h3
              · rw [List.erase_cons_tail (by simp; omega), List.erase_cons_tail (by simp; omega)] at h3
                simpa using h3
              · simpa using h3
            show y ∈ v ∨ y ∈ List.filterMap _ _
            rw [List.filterMap_append]
            rcases hy' with rfl | rfl
            · exact C1.d_def.imp List.mem_of_mem_take (fun h => List.mem_append_left _ h)
            · exact C2.d_def.imp List.mem_of_mem_drop (fun h => List.mem_append_right _ h)
          · rfl
    · exact Or.inr (by rw [eD]; exact List.mem_append_right _ (List.mem_singleton_self _))
    · intro σ O scry st m tr u us hu hr
      cases u with
      | atom a => cases hu
      | cell a b =>
        have hu' : ((Rets.parts p a).bind fun x => (Rets.parts q b).map fun y => x ++ y) = some us := hu
        obtain ⟨ua, ha, hu'⟩ := Option.bind_eq_some_iff.1 hu'
        obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.1 hu'
        obtain ⟨r1, r2⟩ := mapM_take_drop v _ p.size hr
        rw [List.take_left' (Rets.parts_length ha)] at r1
        rw [List.drop_left' (Rets.parts_length ha)] at r2
        obtain ⟨m1, e1, d1, f1⟩ := C1.run O scry st m tr a ua ha r1
        have r2' : (v.drop p.size).mapM (fun r => read r m1) = some ub := by
          rw [← r2]
          exact mapM_congr_mem (fun r hr => read_congr (f1 r (hv r (List.mem_of_mem_drop hr))))
        obtain ⟨m2, e2, d2, f2⟩ := C2.run O scry st m1 tr b ub hb r2'
        have d1' : read dp m2 = some a := by rw [read_congr (f2 dp dpl)]; exact d1
        refine ⟨store (g.re + k1 + k2) (Noun.cell a b) m2, ?_, read_put _ _ _, fun x hx => ?_⟩
        · rw [List.append_assoc, runOps_append O scry op (rtlHead_cons (fun p hp => by
              rcases List.mem_append.1 hp with hp | hp
              · exact C2.cons p hp
              · exact ⟨_, _, _, List.mem_singleton.1 hp⟩)), e1, Option.bind_some]
          show runOps O scry st m1 tr (oq ++ [Pole.con dp dq (g.re + k1 + k2)]) = _
          rw [runOps_append O scry oq rfl, e2, Option.bind_some]
          show runOps O scry st m2 tr [Pole.con dp dq (g.re + k1 + k2)] = _
          simp [runOps, execPole, localPole, d1', d2, takeParts, store]
        · show HoonMap.get (HoonMap.put m2 _ _) x = _
          rw [HoonMap.get_put, ite_eq_right (by omega), f2 x (by show x < g.re + k1; omega), f1 x hx]

/-- The registers of parts that are not among `rs` are not changed. -/
theorem get_storeParts : ∀ (rs : List Nat) (us : List Noun) (m : Regs) (x : Nat), x ∉ rs →
    HoonMap.get (storeParts rs us m) x = HoonMap.get m x
  | [], us, m, x, _ => by cases us <;> rfl
  | r :: rs, [], m, x, _ => rfl
  | r :: rs, u :: us, m, x, h => by
    show HoonMap.get (storeParts rs us (HoonMap.put m r (some u))) x = _
    rw [get_storeParts rs us _ x (fun hx => h (List.mem_cons_of_mem _ hx)), HoonMap.get_put,
      ite_eq_right (fun e => h (by rw [e]; exact List.mem_cons_self))]

/-- The parts are in their registers. -/
theorem read_storeParts : ∀ (rs : List Nat) (us : List Noun) (m : Regs), rs.length = us.length → rs.Nodup →
    rs.mapM (fun r => read r (storeParts rs us m)) = some us
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | r :: rs, u :: us, m, h, hn => by
    have hr : r ∉ rs := (List.nodup_cons.1 hn).1
    have h1 : read r (storeParts (r :: rs) (u :: us) m) = some u := by
      show read r (storeParts rs us (store r u m)) = _
      rw [read_congr (get_storeParts rs us _ r hr)]
      exact read_put _ _ _
    have h2 : rs.mapM (fun r' => read r' (storeParts (r :: rs) (u :: us) m)) = some us :=
      read_storeParts rs us (store r u m) (Nat.succ.inj h) (List.nodup_cons.1 hn).2
    rw [List.mapM_cons, h1, h2]; rfl

/-! ## 2. The ops of the block `opt` -/

/-- **The ops `KO` of the block `opt`**: the call of `b` with the registers `v`, the `%rtl` ops, and the conses.  They
define registers from `lo` up to `hi`, `dO` among them, and leave the product in `dO`.  `np`: the call op is none that
hands on parts, so the table of the shapes is not read. -/
structure OptOps (KO : List Pole) (dO lo hi : Nat) (b : Bell) (v : List Nat) (md : Bool) (ret : Rets) (np : Prop) :
    Prop where
  noSplit : ∀ p ∈ KO, splitOf p = none
  dst : ∀ x ∈ dstsOf KO, lo ≤ x ∧ x < hi
  nodup : (dstsOf KO).Nodup
  regs : ∀ p ∈ KO, ∀ x ∈ Opt.poleRegs p, x ∈ v ∨ x ∈ dstsOf KO
  reads : ∀ i op, KO[i]? = some op → ∀ x ∈ Opt.aliasReads op, x ∈ v ∨ x ∈ dstsOf (KO.take i)
  dO_def : dO ∈ dstsOf KO
  run : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st st' : σ) (m : Regs) (tr : Trace) (vs : List Noun) (ton : Tone),
    v.mapM (fun r => read r m) = some vs → O.call st b md vs tr scry = some (ton, st') →
    (∀ p, ton = Tone.zero p → np ∨ O.rets st' b = some ret) →
    (∀ p, ton = Tone.zero p → (ret.parts p).isSome = true) →
    match ton with
    | Tone.zero p => ∃ m', runOps O scry st m tr KO = some (Tone.zero (A 0), m', tr, st') ∧ read dO m' = some p ∧
        ∀ x, x < lo → HoonMap.get m' x = HoonMap.get m x
    | Tone.one bl => runOps O scry st m tr KO = some (Tone.one bl, m, tr, st')
    | Tone.two t => runOps O scry st m tr KO = some (Tone.two t, m, tr, st')

theorem OptOps.opsCel {KO : List Pole} {dO lo hi : Nat} {b : Bell} {v : List Nat} {md : Bool} {ret : Rets} {np : Prop}
    (W : OptOps KO dO lo hi b v md ret np) : OpsCel KO := OpsCel.of_noSplit W.noSplit

theorem OptOps.dO_mem {KO : List Pole} {dO lo hi : Nat} {b : Bell} {v : List Nat} {md : Bool} {ret : Rets} {np : Prop}
    (W : OptOps KO dO lo hi b v md ret np) : lo ≤ dO ∧ dO < hi := W.dst _ W.dO_def

theorem OptOps.ren {KO : List Pole} {dO lo hi : Nat} {b : Bell} {v : List Nat} {md : Bool} {ret : Rets} {np : Prop}
    (W : OptOps KO dO lo hi b v md ret np) (u : Nat → Nat) (hd : ∀ x, lo ≤ x → u x = x) (hv : ∀ x ∈ v, u x = x) :
    KO.map (renPole u) = KO := by
  have : ∀ L : List Pole, (∀ p ∈ L, p ∈ KO) → L.map (renPole u) = L := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p L ih =>
      intro hL
      rw [List.map_cons, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)),
        renPole_id u p (fun x hx => (W.regs p (hL p List.mem_cons_self) x hx).elim (hv x)
          (fun h => hd x (W.dst x h).1))]
  exact this KO (fun _ h => h)

/-- **The block `opt` of the model has such ops**: a call op, the `%rtl` ops of the registers `lo` up to
`lo + ret.size`, and the conses of `+whole-of`. -/
theorem OptOps.mk' {pl : Pole} {b : Bell} {v : List Nat} {md : Bool} {ret : Rets} {r0 lo hi dO : Nat} {rest : List Nat}
    {kon : List Pole} (hpl : CallOp pl b v r0 md) (hno : pl.partsOf = none → ret = Rets.one)
    (hr : List.range' lo ret.size = r0 :: rest) (hv : ∀ x ∈ v, x < lo) (hhi : lo + ret.size ≤ hi)
    (C : ConsOK (r0 :: rest) (lo + ret.size) hi ret kon dO) :
    OptOps (pl :: (rtls rest ++ kon)) dO lo hi b v md ret (pl.partsOf = none) := by
  have hK : CallOps (pl :: rtls rest) b v (r0 :: rest) md ret :=
    ⟨pl, r0, rest, rfl, rfl, hpl, by rw [← hr]; exact List.length_range', hno⟩
  have hR : ∀ x ∈ r0 :: rest, lo ≤ x ∧ x < lo + ret.size := fun x hx => by
    rw [← hr, List.mem_range'_1] at hx; exact hx
  have eK : pl :: (rtls rest ++ kon) = (pl :: rtls rest) ++ kon := rfl
  have eD : dstsOf (pl :: (rtls rest ++ kon)) = (r0 :: rest) ++ dstsOf kon := by
    rw [eK]
    show List.filterMap _ _ = _
    rw [List.filterMap_append, hK.dsts]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [eK] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hK.noSplit p hp
    · obtain ⟨a, b, e, rfl⟩ := C.cons p hp; rfl
  · intro x hx
    rw [eD] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hR x hx; omega
    · have := C.dst x hx; omega
  · rw [eD]
    refine List.nodup_append.2 ⟨by rw [← hr]; exact List.nodup_range', C.nodup, fun a ha b hb e => ?_⟩
    have := hR a ha; have := C.dst b hb; omega
  · intro p hp x hx
    rw [eD]
    rw [eK] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (hK.regs p hp x hx).elim (fun h => Or.inr (List.mem_append_left _ h)) Or.inl
    · exact Or.inr ((C.regs p hp x hx).elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h))
  · intro i op hi x hx
    rw [eK] at hi ⊢
    rcases Nat.lt_or_ge i (pl :: rtls rest).length with h | h
    · rw [List.getElem?_append_left h] at hi
      exact Or.inl (hK.reads op (List.mem_of_getElem? hi) x hx)
    · rw [List.getElem?_append_right h] at hi
      rw [List.take_append, List.take_of_length_le h]
      refine Or.inr ?_
      show x ∈ List.filterMap _ _
      rw [List.filterMap_append, hK.dsts]
      exact (C.reads _ op hi x hx).elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h)
  · rw [eD]
    exact C.d_def.elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h)
  · intro σ O scry st st' m tr vs ton hr1 hO hrt hp
    have h1 := runOps_calls O scry hK st st' m tr vs ton hr1 hO
      (fun _ p hp' => (hrt p hp').elim (fun h => Or.inr ⟨hno h, fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h
        · obtain ⟨j, r, _, rfl⟩ := mem_rtlsFrom rest 1 (show q ∈ rtlsFrom 1 rest from hq); rfl⟩) (fun h => Or.inl (by rw [h]; rfl))) hp
    have h2 := runOps_append O scry (pl :: rtls rest) (rtlHead_cons C.cons) st m tr
    rw [h1] at h2
    cases ton with
    | one bl => exact h2
    | two t => exact h2
    | zero p =>
      obtain ⟨us, hus⟩ := Option.isSome_iff_exists.1 (hp p rfl)
      have hlen : (r0 :: rest).length = us.length := by
        rw [Rets.parts_length hus, ← hr, List.length_range']
      have hnd : (r0 :: rest).Nodup := by rw [← hr]; exact List.nodup_range'
      obtain ⟨m', e, hd, hf⟩ := C.run O scry st' (storeParts (r0 :: rest) us m) tr p us hus
        (read_storeParts _ _ _ hlen hnd)
      refine ⟨m', ?_, hd, fun x hx => ?_⟩
      · simp only [Option.bind_some, hus, Option.getD_some] at h2
        rw [eK, h2]
        exact e
      · rw [hf x (by omega)]
        exact get_storeParts _ _ _ _ (fun h => by have := hR x h; omega)

/-- **The step of the block `opt`**: the oracle's answer, and on a product the hop with the register that holds it. -/
theorem OptOps.step {KO : List Pole} {dO lo hi : Nat} {b : Bell} {v : List Nat} {md : Bool} {ret : Rets} {np : Prop}
    (W : OptOps KO dO lo hi b v md ret np) (O : Oracle σ) (scry : Noun) (o t : Nat) (st st' : σ) (m : Regs)
    (tr : Trace) (vs : List Noun) (ton : Tone) (hv : v.mapM (fun r => read r m) = some vs)
    (hO : O.call st b md vs tr scry = some (ton, st')) (hrt : ∀ p, ton = Tone.zero p → np ∨ O.rets st' b = some ret)
    (hp : ∀ p, ton = Tone.zero p → (ret.parts p).isSome = true) :
    match ton with
    | Tone.zero p => ∃ m', blockStep O scry ⟨[], KO, Termin.hop ⟨[some dO], t⟩⟩ [] st m tr ⟨[], o⟩ =
          some (.inr (st', m', tr, ⟨[some dO], t⟩)) ∧ read dO m' = some p ∧
        ∀ x, x < lo → HoonMap.get m' x = HoonMap.get m x
    | Tone.one bl => blockStep O scry ⟨[], KO, Termin.hop ⟨[some dO], t⟩⟩ [] st m tr ⟨[], o⟩ =
        some (.inl (Tone.one bl, st'))
    | Tone.two t' => blockStep O scry ⟨[], KO, Termin.hop ⟨[some dO], t⟩⟩ [] st m tr ⟨[], o⟩ =
        some (.inl (Tone.two t', st')) := by
  have h := W.run O scry st st' m tr vs ton hv hO hrt hp
  cases ton with
  | zero p =>
    obtain ⟨m', e, hd, hf⟩ := h
    exact ⟨m', by simp [blockStep, evalPass, evalPassLoop, e, finStep], hd, hf⟩
  | one bl => simp only at h ⊢; simp [blockStep, evalPass, evalPassLoop, h, finStep]
  | two t' => simp only at h ⊢; simp [blockStep, evalPass, evalPassLoop, h, finStep]

theorem OptOps.weaken {KO : List Pole} {dO lo hi : Nat} {b : Bell} {v : List Nat} {md : Bool} {ret : Rets} {np np' : Prop}
    (W : OptOps KO dO lo hi b v md ret np) (h : np' → np) : OptOps KO dO lo hi b v md ret np' :=
  ⟨W.noSplit, W.dst, W.nodup, W.regs, W.reads, W.dO_def, fun O scry st st' m tr vs ton hv hO hrt hp =>
    W.run O scry st st' m tr vs ton hv hO (fun p e => (hrt p e).imp h id) hp⟩

/-! The steps of the model in the state with the soft calls. -/

theorem liftS_retsRegs (ret : Rets) (s : GenSf TM) :
    liftS (retsRegs ret) s = some (List.range' s.g.re ret.size, reMore s ret.size) := by
  show (regsN ret.size s.g).map _ = _
  rw [regsN_eq]; rfl

theorem lest_inv {regs : List Nat} {r0 : Nat} {rest : List Nat} {s s' : GenSf TM}
    (h : liftS (lest regs) s = some ((r0, rest), s')) : regs = r0 :: rest ∧ s' = s := by
  cases regs with
  | nil => cases h
  | cons a l =>
    have h' : some ((a, l), s) = some ((r0, rest), s') := h
    cases h'; exact ⟨rfl, rfl⟩

theorem liftS_wholeOf {ret : Rets} {v : List Nat} {s s' : GenSf TM} {n : Nat} {kon : List Pole} {d : Nat}
    (h : liftS (wholeOf ret v) (reMore s n) = some ((kon, d), s')) (hl : v.length = ret.size)
    (hv : ∀ x ∈ v, x < s.g.re + n) :
    ∃ c, s' = reMore s (n + c) ∧ ConsOK v (s.g.re + n) (s.g.re + (n + c)) ret kon d := by
  obtain ⟨⟨x, g'⟩, hw, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨c, rfl, C⟩ := wholeOf_ok ret v _ g' kon d hl hv hw
  refine ⟨c, ?_, ?_⟩
  · simp only [reMore, Nat.add_assoc]
  · have e : s.g.re + (n + c) = s.g.re + n + c := (Nat.add_assoc _ _ _).symm
    rw [e]; exact C

theorem liftO_inv {α : Type} {o : Option α} {x : α} {s s' : GenSf TM}
    (h : liftS (liftO o) s = some (x, s')) : o = some x ∧ s' = s := by
  cases o with
  | none => simp [liftS, liftO] at h
  | some y => simp [liftS, liftO] at h; exact ⟨by rw [h.1], h.2.symm⟩

/-- `+re` asked `n` times changes nothing but `re-gen`. -/
theorem MonoExt.more {s : GenSf TM} (h : StOK s) (n : Nat) : MonoExt s (reMore s n) :=
  ⟨StOK_reMore h n, Nat.le_refl _, Nat.le_add_right _ _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end Formalization.SkaModel.RunSpec

/-! ## 3. The view across the blocks -/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.Opt (ReadAt)
open Lazy

set_option maxHeartbeats 1600000 in
/-- **(TRY-N) with a list of ops in the block `opt`** (`tryN_vw` of `RunVwTry.lean`): the ops `KO` read registers of
the callee's need and registers that earlier ops of `KO` define, and define the register `dO` of the product. -/
theorem tryN_vwP {s1 s2 s3 : GenSf TM} {subNed : Need} {out pro o : Nat} {KO : List Pole} {dO dP : Nat} {plP : Pole}
    (hok1 : StOK s1) (hsn : ∀ t, HoonMap.get s1.soft t = none) (hout : out < s1.g.bo) (hpro : pro < s1.g.re)
    (X2 : MonoExt s1 s2) (hbo2 : s2.g.bo = s1.g.bo + 3) (hre2 : s1.g.re + 1 < s2.g.re)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (hlt : liftS (monoTryLoop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1)) s2 = some (o, s3))
    (hbM : HoonMap.get (unpM s2.g) s1.g.bo =
      some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩)
    (hbO : HoonMap.get (unpM s2.g) (s1.g.bo + 1) =
      some ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩)
    (hbP : HoonMap.get (unpM s2.g) (s1.g.bo + 2) =
      some ⟨[], [plP], Termin.hop ⟨[some dP], s1.g.bo⟩⟩)
    (hdO : dO ∈ KO.filterMap aliasDst) (hlO : s1.g.re < dO) (hlP : s1.g.re < dP)
    (hrO : ∀ i op, KO[i]? = some op → ∀ x ∈ aliasReads op, x ∈ flattenNeed subNed ∨ x ∈ (KO.take i).filterMap aliasDst)
    (hdP : aliasDst plP = some dP) (hrP : ∀ x ∈ aliasReads plP, x = s1.g.re + 1)
    (hnj : NoJmp s3 o) :
    VwG s1 s3 [] out [pro] [] o [s1.g.re + 1] := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsn2 : ∀ t, HoonMap.get s2.soft t = none := fun t => by rw [X2.soft]; exact hsn t
  have hc2 : s2.g.cond = s1.g.cond := X2.cond
  have a1 : s1.g.re + 1 < s2.g.re := hre2
  have a2 : HoonMap.get s2.g.cond (s1.g.re + 1) = none := by
    rw [hc2]; exact cond_none_of_ge hok1 (Nat.le_succ _)
  have a3 : ∀ k ∈ flattenNeed subNed, k < s2.g.re := fun k hk => by have := hsr k hk; omega
  have a4 : ∀ k ∈ flattenNeed subNed, HoonMap.get s2.g.cond k = none := fun k hk => by rw [hc2]; exact hsc k hk
  have a5 : s1.g.bo + 1 < s2.g.bo := by omega
  have a6 : s1.g.bo + 2 < s2.g.bo := by omega
  obtain ⟨⟨XL, _⟩, _, _⟩ := mono_loop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) s2 s3 o hlt X2.ok hsn2
    a1 a3 a2 a4 a5 a6
  obtain ⟨TG, AG⟩ := mono_loopG (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) s2 s3 o hlt X2.ok
    ⟨hsn2 _, hsn2 _⟩ a1 a2 a3 a4 a5 a6
  have X : MonoExt s1 s3 := X2.trans XL
  have hsn3 : ∀ t, HoonMap.get s3.soft t = none := fun t => by rw [X.soft]; exact hsn t
  -- the three blocks of the call in the open code behind
  have hbM3 : HoonMap.get (unpM s3.g) s1.g.bo =
      some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
    rw [XL.frame _ (by omega)]; exact hbM
  have hbO3 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) =
      some ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩ := by
    rw [XL.frame _ (by omega)]; exact hbO
  have hbP3 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) =
      some ⟨[], [plP], Termin.hop ⟨[some dP], s1.g.bo⟩⟩ := by
    rw [XL.frame _ (by omega)]; exact hbP
  -- the view at the new labels
  have hnew : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ y, s1.g.bo ≤ y →
      viewE F s3 y = HoonMap.get (unpM s3.g) y :=
    fun F hF y hy => viewE_newAt hF hsn3 hy (by omega)
  -- what is live at `merge` is live at `out` before and is not `pro`
  have liveM : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ x, Live (viewE F s3) s1.g.bo x →
      x ≠ pro ∧ Live (viewE F s1) out x := by
    intro F hF x hl
    have hb : viewE F s3 s1.g.bo = some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
      rw [hnew F hF _ (Nat.le_refl _)]; exact hbM3
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_op_or_fin hr with ⟨op, hop, hx⟩ | hx
      · have e : op = Pole.mov s1.g.re pro := by simpa using hop
        rw [e] at hx
        exact absurd (List.mem_singleton.2 (aliasReads_mov hx)) hp
      · have : False := by simpa [finRegs, Opt.jmpRegs] using hx
        exact this.elim
    · have e : j = ⟨[], out⟩ := by simpa [getJmps] using hj
      rw [e] at hlj
      exact ⟨fun e' => hd (by simp [blockDefs, aliasDst, e']), Live.oldTry hok1 X hF hout hlj⟩
  -- what is live at `opt`
  have liveO : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ x, Live (viewE F s3) (s1.g.bo + 1) x →
      x ∈ flattenNeed subNed ∨ (x ≠ pro ∧ Live (viewE F s1) out x) := by
    intro F hF x hl
    have hb : viewE F s3 (s1.g.bo + 1) = some ⟨[], KO, Termin.hop ⟨[some dO], s1.g.bo⟩⟩ := by
      rw [hnew F hF _ (Nat.le_succ _)]; exact hbO3
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_iff.1 hr with ⟨op, hop, hx⟩ | ⟨ei, hx⟩
      · exact (hrO i op hop x hx).elim Or.inl (fun h => absurd h hd)
      · have ex : x = dO := by simpa [finRegs, Opt.jmpRegs] using hx
        have ei' : i = KO.length := ei
        rw [ei', List.take_length, ex] at hd
        exact absurd hdO hd
    · have e : j = ⟨[some dO], s1.g.bo⟩ := by simpa [getJmps] using hj
      rw [e] at hlj
      exact Or.inr (liveM F hF x hlj)
  -- what is live at `pes`
  have liveP : ∀ (F : List (LazyEnt LS)), FlightOK s1 F → ∀ x, Live (viewE F s3) (s1.g.bo + 2) x →
      x = s1.g.re + 1 ∨ (x ≠ pro ∧ Live (viewE F s1) out x) := by
    intro F hF x hl
    have hb : viewE F s3 (s1.g.bo + 2) = some ⟨[], [plP], Termin.hop ⟨[some dP], s1.g.bo⟩⟩ := by
      rw [hnew F hF _ (by omega)]; exact hbP3
    rcases Live.inv hl hb with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hlj, hd⟩
    · rcases readAt_iff.1 hr with ⟨op, hop, hx⟩ | ⟨ei, hx⟩
      · have e : op = plP := List.mem_singleton.1 (List.mem_of_getElem? hop)
        rw [e] at hx
        exact Or.inl (hrP x hx)
      · have ex : x = dP := by simpa [finRegs, Opt.jmpRegs] using hx
        have ei' : i = 1 := ei
        rw [ei'] at hd
        exact absurd (by simp [hdP, ex]) hd
    · have e : j = ⟨[some dP], s1.g.bo⟩ := by simpa [getJmps] using hj
      rw [e] at hlj
      exact Or.inr (liveM F hF x hlj)
  -- what is defined at or below `merge`
  have defM : ∀ (F : List (LazyEnt LS)), FlightOK s1 F →
      (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s1.g.re) → ∀ r, DefB (viewE F s3) s1.g.bo r →
      r = s1.g.re ∨ r < s1.g.re := by
    intro F hF hFr r hd
    have hb : viewE F s3 s1.g.bo = some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
      rw [hnew F hF _ (Nat.le_refl _)]; exact hbM3
    obtain ⟨z, bz, hg, hz, hdz⟩ := hd
    rcases gFrom_inv hg with e | ⟨b, j, hb', hj, hg'⟩
    · rw [e, hb] at hz
      cases hz
      have : r = s1.g.re ∨ r = pro := by simpa [blockDefs, aliasDst] using hdz
      rcases this with e' | e'
      · exact Or.inl e'
      · exact Or.inr (by rw [e']; exact hpro)
    · rw [hb] at hb'
      cases hb'
      have e : j = ⟨[], out⟩ := by simpa [getJmps] using hj
      rw [e] at hg'
      obtain ⟨_, hzl⟩ := gFrom_oldTry hok1 X hF hg' hout
      rw [viewE_oldTry hok1 X hF hzl] at hz
      exact Or.inr (viewE_defs_lt hok1 hFr hz hdz)
  refine ⟨fun F hF hA => ?_, fun F X' hF hA hFr hX hND hNS => ⟨?_, ArgNS.of_noJmp hnj.blk _⟩,
    fun F X' hF hA hFr hX h0 => SrcSide.of_noCall hsn3 F o _⟩
  · -- (LIVE-REL)
    show LiveRel (viewE F s1) (viewE F s3) [out] [pro] [o] [s1.g.re + 1]
    intro h' hh' x hx
    rw [List.mem_singleton.1 hh'] at hx
    have T := TG (viewE F s3) (fun y hy _ => hnew F hF y (by omega))
    rcases Live.tryG T hx with e | ⟨hn, hl⟩ | hl
    · exact Or.inl (List.mem_singleton.2 e)
    · rcases liveO F hF x hl with h1 | ⟨h1, h2⟩
      · exact absurd h1 hn
      · exact Or.inr ⟨fun hm => h1 (List.mem_singleton.1 hm), out, List.mem_singleton.2 rfl, h2⟩
    · rcases liveP F hF x hl with h1 | ⟨h1, h2⟩
      · exact Or.inl (List.mem_singleton.2 h1)
      · exact Or.inr ⟨fun hm => h1 (List.mem_singleton.1 hm), out, List.mem_singleton.2 rfl, h2⟩
  · -- (ARG-ND)
    show ArgND (viewE F s3)
    refine ArgND.extTry hok1 X hF hsn3 (fun y b j hy hb hj r hr hd => ?_) hND
    by_cases hy3 : y < s1.g.bo + 3
    · have hy' : y = s1.g.bo ∨ y = s1.g.bo + 1 ∨ y = s1.g.bo + 2 := by omega
      rcases hy' with e | e | e
      · rw [e, hbM3] at hb
        cases hb
        have ej : j = ⟨[], out⟩ := by simpa [getJmps] using hj
        rw [ej] at hr
        cases hr
      · rw [e, hbO3] at hb
        cases hb
        have ej : j = ⟨[some dO], s1.g.bo⟩ := by simpa [getJmps] using hj
        rw [ej] at hr hd
        have er : r = dO := by simpa using hr
        rcases defM F hF hFr r hd with h1 | h1 <;> omega
      · rw [e, hbP3] at hb
        cases hb
        have ej : j = ⟨[some dP], s1.g.bo⟩ := by simpa [getJmps] using hj
        rw [ej] at hr hd
        have er : r = dP := by simpa using hr
        rcases defM F hF hFr r hd with h1 | h1 <;> omega
    · rw [AG y b (by omega) hb j hj] at hr
      cases hr

end Formalization.SkaModel.Total
