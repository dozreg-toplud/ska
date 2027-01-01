import proofs.Sound.Compile.FinBakedLoads

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The conses of `+whole-need` and `+whole-pre`

`wholeNeed ned` (the model of `+whole-need`, `proofs/Model/Ska/CoerceLazy.lean`) hands back the need `bot` with a
register for the noun and for each cell of it, and the conses `ops` that fill those registers, inner first.
`wholePre ned tar kon` conses where the target `tar` wants whole a noun that `ned` has in parts alone.

This file is the meaning of the conses (`KonSem`): from the state `g` to `g'` only `re-gen` moves; the ops name
registers of `ned` and new ones; a register of `bot` is a register of `ned` or a new one, and every register of
`ned` is one of `bot`; and on a store that holds the parts of a noun by `ned` the ops return, write new
registers only, and the store holds the noun by `bot`: a consed register holds the noun that the callers took
apart.

* `KonSem.refl`, `KonSem.pair`, `KonSem.con`: no cons, the conses of two halves, one more `%con` on top.
* `wholeNeed_sem`, `wholePre_sem`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem mem_pair_left {h t : Need} {x : Nat} (hx : x ∈ flattenNeed h) : x ∈ flattenNeed (Need.pair h t) :=
  List.mem_append_left _ hx

theorem mem_pair_right {h t : Need} {x : Nat} (hx : x ∈ flattenNeed t) : x ∈ flattenNeed (Need.pair h t) :=
  List.mem_append_right _ hx

/-- The register at the top of a need is one of its registers. -/
theorem needTop_mem {n : Need} {r : Nat} (h : needTop n = some r) : r ∈ flattenNeed n := by
  cases n with
  | none => cases h
  | pair p q => cases h
  | lax g x a b => cases h
  | this x =>
    have e : some x = some r := h
    cases e
    exact List.mem_singleton.2 rfl
  | both x a b =>
    have e : some x = some r := h
    cases e
    exact List.mem_cons_self ..

/-- The register at the top of a need holds the noun. -/
theorem holds_top {n : Need} {r : Nat} {v : Noun} {m : Regs} (h : needTop n = some r) (hh : Holds n v m) :
    read r m = some v := by
  cases n with
  | none => cases h
  | pair p q => cases h
  | lax g x a b => cases h
  | this x =>
    have e : some x = some r := h
    cases e
    exact read_of_get hh
  | both x a b =>
    have e : some x = some r := h
    cases e
    cases v with
    | atom k => exact hh.elim
    | cell c d => exact read_of_get hh.1

/-! ## Ops one after the other

The four facts about `runOps` that the files of the conses use.  Ops behind other ops run on the store those
left when they do not begin with a `%rtl` (which belongs to the call in front of it); conses and moves are
plain ops (`PlainOps`, `proofs/Sound/Run/RunPrep.lean`), so a list of them never begins with one. -/

/-- A list of `%con` is a list of plain ops. -/
theorem plainOps_con {K : List Pole} (h : ∀ p ∈ K, ∃ a b d, p = Pole.con a b d) : PlainOps K := by
  intro p hp
  obtain ⟨a, b, d, rfl⟩ := h p hp
  rfl

/-- A list of `%con` and `%mov` is a list of plain ops. -/
theorem plainOps_kon {K : List Pole}
    (h : ∀ p ∈ K, (∃ a b d, p = Pole.con a b d) ∨ (∃ s d, p = Pole.mov s d)) : PlainOps K := by
  intro p hp
  rcases h p hp with ⟨a, b, d, rfl⟩ | ⟨s, d, rfl⟩ <;> rfl

theorem runOpsNil {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (M : Regs) (tr : Trace) :
    runOps O scry st M tr [] = some (Tone.zero (A 0), M, tr, st) := runOps_nil O scry st M tr

/-- Ops that return, and more ops behind them that do not begin with a `%rtl`. -/
theorem runOps_seq {σ : Type} {O : Oracle σ} {scry : Noun} {st : σ} {M M1 : Regs} {tr : Trace} {a : List Pole}
    (h : runOps O scry st M tr a = some (Tone.zero (A 0), M1, tr, st)) (b : List Pole) (hb : rtlHead b = false) :
    runOps O scry st M tr (a ++ b) = runOps O scry st M1 tr b := by
  rw [runOps_append O scry a hb, h]
  rfl

/-- One `%con` behind ops that return. -/
theorem runOps_snoc_con {σ : Type} {O : Oracle σ} {scry : Noun} {st : σ} {M M2 : Regs} {tr : Trace}
    {ops : List Pole} {rh rt : Nat} (d : Nat) {x y : Noun}
    (h : runOps O scry st M tr ops = some (Tone.zero (A 0), M2, tr, st)) (hh : read rh M2 = some x)
    (ht : read rt M2 = some y) :
    runOps O scry st M tr (ops ++ [Pole.con rh rt d]) =
      some (Tone.zero (A 0), HoonMap.put M2 d (some (C x y)), tr, st) := by
  rw [runOps_seq h _ rfl]
  simp [runOps, execPole, localPole, hh, ht, store]

/-- One `%mov` behind ops that return. -/
theorem runOps_snoc_mov {σ : Type} {O : Oracle σ} {scry : Noun} {st : σ} {M M2 : Regs} {tr : Trace}
    {ops : List Pole} {w : Nat} (r : Nat) {u : Option Noun}
    (h : runOps O scry st M tr ops = some (Tone.zero (A 0), M2, tr, st)) (hg : HoonMap.get M2 w = some u) :
    runOps O scry st M tr (ops ++ [Pole.mov w r]) = some (Tone.zero (A 0), HoonMap.put M2 r u, tr, st) := by
  rw [runOps_seq h _ rfl]
  simp [runOps, execPole, localPole, move, hg]

/-- **What conses do**: `ops` made from the state `g` to `g'` take a store that holds a noun by `ned` to one
that holds it by `bot`. -/
structure KonSem (g g' : Gen TM) (ned bot : Need) (ops : List Pole) : Prop where
  /-- Only `re-gen` moves. -/
  gen : ∃ n, g' = { g with re := n }
  re_le : g.re ≤ g'.re
  /-- The ops name registers of the need and new ones. -/
  regs : ∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x < g'.re ∧ (x ∈ flattenNeed ned ∨ g.re ≤ x)
  /-- A register of the need with the consed nouns is a register of the need or a new one. -/
  regsB : ∀ x ∈ flattenNeed bot, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)
  /-- Every register of the need is still there. -/
  old : ∀ x ∈ flattenNeed ned, x ∈ flattenNeed bot
  nodup : (flattenNeed ned).Nodup → (flattenNeed bot).Nodup
  /-- Every op is a `%con`. -/
  kind : ∀ p ∈ ops, ∃ a b d, p = Pole.con a b d
  /-- On a store that holds the noun by `ned` the ops return, write new registers only, and the store holds
  the noun by `bot`. -/
  sem : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (v : Noun) (M : Regs), Holds ned v M →
    ∃ M2, runOps O scry st M tr ops = some (Tone.zero (A 0), M2, tr, st) ∧
      (∀ y, (y < g.re ∨ g'.re ≤ y) → HoonMap.get M2 y = HoonMap.get M y) ∧ Holds bot v M2
  /-- With no cons the need is the one given. -/
  same : ops = [] → bot = ned
  /-- The conses write distinct registers, all new. -/
  dst : (ops.filterMap Opt.aliasDst).Nodup ∧ ∀ d ∈ ops.filterMap Opt.aliasDst, g.re ≤ d ∧ d < g'.re
  /-- A store that holds the noun by `bot` holds it by `ned`. -/
  back : ∀ (v : Noun) (M : Regs), Holds bot v M → Holds ned v M
  /-- A noun that fits the need fits the need with the consed nouns. -/
  fit : ∀ v : Noun, fits ned v = true → fits bot v = true

/-- The conses are plain ops. -/
theorem KonSem.plain {g g' : Gen TM} {ned bot : Need} {ops : List Pole} (K : KonSem g g' ned bot ops) :
    PlainOps ops := plainOps_con K.kind

/-- No cons. -/
theorem KonSem.refl (g : Gen TM) (ned : Need) : KonSem g g ned ned [] where
  gen := ⟨g.re, rfl⟩
  re_le := Nat.le_refl _
  regs := fun p hp => nomatch hp
  regsB := fun x hx => Or.inl hx
  old := fun x hx => hx
  nodup := fun h => h
  kind := fun p hp => nomatch hp
  sem := fun O scry st tr v M hh => ⟨M, runOpsNil O scry st M tr, fun _ _ => rfl, hh⟩
  same := fun _ => rfl
  dst := ⟨List.nodup_nil, fun d hd => nomatch hd⟩
  back := fun _ _ h => h
  fit := fun _ h => h

/-- **The conses of the two halves of a cell**, one after the other. -/
theorem KonSem.pair {g g1 g2 : Gen TM} {p q h t : Need} {a b : List Pole}
    (K1 : KonSem g g1 p h a) (K2 : KonSem g1 g2 q t b)
    (hp : ∀ r ∈ flattenNeed p, r < g.re) (hq : ∀ r ∈ flattenNeed q, r < g.re) :
    KonSem g g2 (Need.pair p q) (Need.pair h t) (a ++ b) := by
  have hre1 := K1.re_le
  have hre2 := K2.re_le
  have hhlt : ∀ z ∈ flattenNeed h, z < g1.re := fun z hz =>
    (K1.regsB z hz).elim (fun c => Nat.lt_of_lt_of_le (hp z c) hre1) (fun c => c.2)
  refine { gen := ?_, re_le := Nat.le_trans hre1 hre2, regs := ?_, regsB := ?_, old := ?_, nodup := ?_, kind := ?_, sem := ?_, same := ?_, dst := ?_, back := ?_, fit := ?_ }
  · obtain ⟨n1, e1⟩ := K1.gen
    obtain ⟨n2, e2⟩ := K2.gen
    exact ⟨n2, by rw [e2, e1]⟩
  · intro o ho x hx
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨c1, c2⟩ := K1.regs o ho x hx
      exact ⟨Nat.lt_of_lt_of_le c1 hre2, c2.imp mem_pair_left id⟩
    · obtain ⟨c1, c2⟩ := K2.regs o ho x hx
      exact ⟨c1, c2.imp mem_pair_right (fun c => Nat.le_trans hre1 c)⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases K1.regsB x hx with c | c
      · exact Or.inl (mem_pair_left c)
      · exact Or.inr ⟨c.1, Nat.lt_of_lt_of_le c.2 hre2⟩
    · rcases K2.regsB x hx with c | c
      · exact Or.inl (mem_pair_right c)
      · exact Or.inr ⟨Nat.le_trans hre1 c.1, c.2⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact mem_pair_left (K1.old x hx)
    · exact mem_pair_right (K2.old x hx)
  · intro hnd
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    obtain ⟨np, nq, hdj⟩ := List.nodup_append.1 hnd'
    show (flattenNeed h ++ flattenNeed t).Nodup
    refine List.nodup_append.2 ⟨K1.nodup np, K2.nodup nq, fun x hx y hy e => ?_⟩
    subst e
    rcases K1.regsB x hx with c | c
    · rcases K2.regsB x hy with d | d
      · exact hdj x c x d rfl
      · have := hp x c; omega
    · rcases K2.regsB x hy with d | d
      · have := hq x d; omega
      · omega
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact K1.kind o ho
    · exact K2.kind o ho
  · intro σ O scry st tr v M hH
    cases v with
    | atom k => exact hH.elim
    | cell x y =>
      obtain ⟨M1, r1, f1, H1⟩ := K1.sem O scry st tr x M hH.1
      have H2' : Holds q y M1 := Holds.congr q y M M1 (fun z hz => f1 z (Or.inl (hq z hz))) hH.2
      obtain ⟨M2, r2, f2, H2⟩ := K2.sem O scry st tr y M1 H2'
      have H1' : Holds h x M2 := Holds.congr h x M1 M2 (fun z hz => f2 z (Or.inl (hhlt z hz))) H1
      refine ⟨M2, ?_, fun z hz => ?_, ⟨H1', H2⟩⟩
      · rw [runOps_seq r1 _ (plainOps_con K2.kind).head]
        exact r2
      · rw [f2 z (by omega), f1 z (by omega)]
  · intro e
    obtain ⟨ea, eb⟩ := List.append_eq_nil_iff.1 e
    rw [K1.same ea, K2.same eb]
  · rw [List.filterMap_append]
    refine ⟨List.nodup_append.2 ⟨K1.dst.1, K2.dst.1, fun x hx y hy e => ?_⟩, fun d hd => ?_⟩
    · subst e
      have := (K1.dst.2 x hx).2
      have := (K2.dst.2 x hy).1
      omega
    · rcases List.mem_append.1 hd with hd | hd
      · exact ⟨(K1.dst.2 d hd).1, Nat.lt_of_lt_of_le (K1.dst.2 d hd).2 hre2⟩
      · exact ⟨Nat.le_trans hre1 (K2.dst.2 d hd).1, (K2.dst.2 d hd).2⟩
  · intro v M hH
    cases v with
    | atom k => exact hH.elim
    | cell x y => exact ⟨K1.back x M hH.1, K2.back y M hH.2⟩
  · intro v hv
    cases v with
    | atom k => exact hv
    | cell x y =>
      have hv' : (fits p x && fits q y) = true := hv
      rw [Bool.and_eq_true] at hv'
      show (fits h x && fits t y) = true
      rw [Bool.and_eq_true]
      exact ⟨K1.fit x hv'.1, K2.fit y hv'.2⟩

/-- **One more `%con` on top**: the two halves have a register for their noun, and a new register gets the
cell. -/
theorem KonSem.con {g g2 : Gen TM} {ned h t : Need} {ops : List Pole} {rh rt : Nat}
    (K : KonSem g g2 ned (Need.pair h t) ops) (eh : needTop h = some rh) (et : needTop t = some rt)
    (hlt : ∀ r ∈ flattenNeed ned, r < g.re) :
    KonSem g { g2 with re := g2.re + 1 } ned (Need.both g2.re h t) (ops ++ [Pole.con rh rt g2.re]) := by
  have hre := K.re_le
  have hblt : ∀ z ∈ flattenNeed (Need.pair h t), z < g2.re := fun z hz =>
    (K.regsB z hz).elim (fun c => Nat.lt_of_lt_of_le (hlt z c) hre) (fun c => c.2)
  have hrh : rh ∈ flattenNeed (Need.pair h t) := mem_pair_left (needTop_mem eh)
  have hrt : rt ∈ flattenNeed (Need.pair h t) := mem_pair_right (needTop_mem et)
  refine { gen := ?_, re_le := ?_, regs := ?_, regsB := ?_, old := ?_, nodup := ?_, kind := ?_, sem := ?_, same := ?_, dst := ?_, back := ?_, fit := ?_ }
  · obtain ⟨n, e⟩ := K.gen
    exact ⟨g2.re + 1, by rw [e]⟩
  · show g.re ≤ g2.re + 1
    omega
  · intro o ho x hx
    show x < g2.re + 1 ∧ _
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨c1, c2⟩ := K.regs o ho x hx
      exact ⟨Nat.lt_succ_of_lt c1, c2⟩
    · have e : o = Pole.con rh rt g2.re := List.mem_singleton.1 ho
      subst e
      simp [Opt.poleRegs] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨Nat.lt_succ_of_lt (hblt _ hrh), (K.regsB _ hrh).imp id (fun c => c.1)⟩
      · exact ⟨Nat.lt_succ_of_lt (hblt _ hrt), (K.regsB _ hrt).imp id (fun c => c.1)⟩
      · exact ⟨Nat.lt_succ_self _, Or.inr hre⟩
  · intro x hx
    show _ ∨ (g.re ≤ x ∧ x < g2.re + 1)
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact Or.inr ⟨hre, Nat.lt_succ_self _⟩
    · exact (K.regsB x hx).imp id (fun c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩)
  · intro x hx
    exact List.mem_cons_of_mem _ (K.old x hx)
  · intro hnd
    show (g2.re :: flattenNeed (Need.pair h t)).Nodup
    exact List.nodup_cons.2 ⟨fun c => Nat.lt_irrefl _ (hblt _ c), K.nodup hnd⟩
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact K.kind o ho
    · exact ⟨rh, rt, g2.re, List.mem_singleton.1 ho⟩
  · intro σ O scry st tr v M hH
    obtain ⟨M2, r2, f2, H2⟩ := K.sem O scry st tr v M hH
    cases v with
    | atom k => exact H2.elim
    | cell x y =>
      have rdh : read rh M2 = some x := holds_top eh H2.1
      have rdt : read rt M2 = some y := holds_top et H2.2
      refine ⟨HoonMap.put M2 g2.re (some (C x y)), ?_, fun z hz => ?_, ?_⟩
      · exact runOps_snoc_con g2.re r2 rdh rdt
      · have hz' : z < g.re ∨ g2.re + 1 ≤ z := hz
        rw [HoonMap.get_put, ite_eq_right (by omega), f2 z (by omega)]
      · have hput : ∀ z ∈ flattenNeed (Need.pair h t),
            HoonMap.get (HoonMap.put M2 g2.re (some (C x y))) z = HoonMap.get M2 z := fun z hz => by
          rw [HoonMap.get_put, ite_eq_right (Nat.ne_of_lt (hblt z hz))]
        exact ⟨by rw [HoonMap.get_put, ite_eq_left rfl],
          Holds.congr h x M2 _ (fun z hz => hput z (mem_pair_left hz)) H2.1,
          Holds.congr t y M2 _ (fun z hz => hput z (mem_pair_right hz)) H2.2⟩
  · intro e
    exact absurd e (by simp)
  · have e1 : ([Pole.con rh rt g2.re] : List Pole).filterMap Opt.aliasDst = [g2.re] := rfl
    rw [List.filterMap_append, e1]
    refine ⟨List.nodup_append.2 ⟨K.dst.1, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy e => ?_⟩, fun d hd => ?_⟩
    · rw [List.mem_singleton] at hy
      subst hy
      subst e
      exact Nat.lt_irrefl _ (K.dst.2 _ hx).2
    · show g.re ≤ d ∧ d < g2.re + 1
      rcases List.mem_append.1 hd with hd | hd
      · have := K.dst.2 d hd
        omega
      · rw [List.mem_singleton] at hd
        omega
  · intro v M hH
    cases v with
    | atom k => exact hH.elim
    | cell x y => exact K.back _ M ⟨hH.2.1, hH.2.2⟩
  · intro v hv
    have h1 := K.fit v hv
    cases v with
    | atom k => exact h1
    | cell x y => exact h1

/-- **The conses of `+whole-need`**: from a need whose registers are below `re-gen`. -/
theorem wholeNeed_sem : ∀ (ned : Need) (g g' : Gen TM) (bot : Need) (ops : List Pole),
    wholeNeed ned g = some ((bot, ops), g') → (∀ r ∈ flattenNeed ned, r < g.re) → KonSem g g' ned bot ops
  | Need.none, g, g', bot, ops, h, _ => by
    unfold wholeNeed at h
    cases h
  | Need.lax _ _ _ _, g, g', bot, ops, h, _ => by
    unfold wholeNeed at h
    cases h
  | Need.this r, g, g', bot, ops, h, _ => by
    unfold wholeNeed at h
    have e : some ((Need.this r, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    exact KonSem.refl g _
  | Need.both r a b, g, g', bot, ops, h, _ => by
    unfold wholeNeed at h
    have e : some ((Need.both r a b, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    exact KonSem.refl g _
  | Need.pair p q, g, g', bot, ops, h, hlt => by
    unfold wholeNeed at h
    obtain ⟨⟨hh, a⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨tt, b⟩, g2, h2, h⟩ := bindC_some h
    have hp : ∀ r ∈ flattenNeed p, r < g.re := fun r hr => hlt r (mem_pair_left hr)
    have hq : ∀ r ∈ flattenNeed q, r < g.re := fun r hr => hlt r (mem_pair_right hr)
    have K1 := wholeNeed_sem p g g1 hh a h1 hp
    have K2 := wholeNeed_sem q g1 g2 tt b h2 (fun r hr => Nat.lt_of_lt_of_le (hq r hr) K1.re_le)
    have h' : (match needTop hh, needTop tt with
      | some rh, some rt => pure (Need.both g2.re hh tt, a ++ b ++ [Pole.con rh rt g2.re])
      | _, _ => crashM : CM TM (Need × List Pole)) ({ g2 with re := g2.re + 1 } : Gen TM) =
        some ((bot, ops), g') := h
    cases eh : needTop hh with
    | none => rw [eh] at h'; cases h'
    | some rh =>
      cases et : needTop tt with
      | none => rw [eh, et] at h'; cases h'
      | some rt =>
        rw [eh, et] at h'
        have e : some ((Need.both g2.re hh tt, a ++ b ++ [Pole.con rh rt g2.re]),
            ({ g2 with re := g2.re + 1 } : Gen TM)) = some ((bot, ops), g') := h'
        cases e
        exact (K1.pair K2 hp hq).con eh et hlt

/-- **The conses of `+whole-pre`**: put behind those handed in. -/
theorem wholePre_sem : ∀ (ned tar : Need) (kon : List Pole) (g g' : Gen TM) (bot : Need) (kon' : List Pole),
    wholePre ned tar kon g = some ((bot, kon'), g') → (∀ r ∈ flattenNeed ned, r < g.re) →
    ∃ ops, kon' = kon ++ ops ∧ KonSem g g' ned bot ops := by
  intro ned
  induction ned with
  | none =>
    intro tar kon g g' bot kon' h _
    simp only [wholePre] at h
    have e : some ((Need.none, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨[], (List.append_nil _).symm, KonSem.refl g _⟩
  | this r =>
    intro tar kon g g' bot kon' h _
    simp only [wholePre] at h
    have e : some ((Need.this r, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨[], (List.append_nil _).symm, KonSem.refl g _⟩
  | both r a b _ _ =>
    intro tar kon g g' bot kon' h _
    simp only [wholePre] at h
    have e : some ((Need.both r a b, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨[], (List.append_nil _).symm, KonSem.refl g _⟩
  | lax x r a b _ _ =>
    intro tar kon g g' bot kon' h _
    simp only [wholePre] at h
    have e : some ((Need.lax x r a b, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨[], (List.append_nil _).symm, KonSem.refl g _⟩
  | pair p q ihp ihq =>
    intro tar kon g g' bot kon' h hlt
    have hp : ∀ r ∈ flattenNeed p, r < g.re := fun r hr => hlt r (mem_pair_left hr)
    have hq : ∀ r ∈ flattenNeed q, r < g.re := fun r hr => hlt r (mem_pair_right hr)
    -- the two halves
    have two : ∀ (th tt : Need), (do
        let (h, kon1) ← wholePre p th kon
        let (t, kon2) ← wholePre q tt kon1
        pure (Need.pair h t, kon2) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
        ∃ ops, kon' = kon ++ ops ∧ KonSem g g' (Need.pair p q) bot ops := by
      intro th tt h
      obtain ⟨⟨hh, k1⟩, g1, h1, h⟩ := bindC_some h
      obtain ⟨⟨t2, k2⟩, g2, h2, h⟩ := bindC_some h
      obtain ⟨a, rfl, K1⟩ := ihp th kon g g1 hh k1 h1 hp
      obtain ⟨b, rfl, K2⟩ := ihq tt (kon ++ a) g1 g2 t2 k2 h2
        (fun r hr => Nat.lt_of_lt_of_le (hq r hr) K1.re_le)
      have K := K1.pair K2 hp hq
      have e : some ((Need.pair hh t2, kon ++ a ++ b), g2) = some ((bot, kon'), g') := h
      cases e
      exact ⟨a ++ b, List.append_assoc _ _ _, K⟩
    -- the cell is consed
    have whole : (do
        let (bot, ops) ← wholeNeed (Need.pair p q)
        pure (bot, kon ++ ops) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
        ∃ ops, kon' = kon ++ ops ∧ KonSem g g' (Need.pair p q) bot ops := by
      intro h
      obtain ⟨⟨b0, ops⟩, g1, h1, h⟩ := bindC_some h
      have K := wholeNeed_sem _ g g1 b0 ops h1 hlt
      have e : some ((b0, kon ++ ops), g1) = some ((bot, kon'), g') := h
      cases e
      exact ⟨ops, rfl, K⟩
    cases tar with
    | none =>
      simp only [wholePre] at h
      have e : some ((Need.pair p q, kon), g) = some ((bot, kon'), g') := h
      cases e
      exact ⟨[], (List.append_nil _).symm, KonSem.refl g _⟩
    | this d => simp only [wholePre] at h; exact whole h
    | both d th tt => simp only [wholePre] at h; exact whole h
    | lax x d th tt => simp only [wholePre] at h; exact two th tt h
    | pair tp tq => simp only [wholePre] at h; exact two tp tq h

/-- **`+whole-pre`, what it does to the state and which registers it names** (no run in the statement, so no
library): only `re-gen` moves, the conses name registers of the need and new ones, a register of the need it
produces is a register of the need or new, and every cons is a `%con`. -/
theorem wholePre_regs (ned tar : Need) (kon : List Pole) (g g' : Gen TM) (bot : Need) (kon' : List Pole)
    (h : wholePre ned tar kon g = some ((bot, kon'), g')) (hlt : ∀ r ∈ flattenNeed ned, r < g.re) :
    ∃ ops, kon' = kon ++ ops ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      (∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x < g'.re ∧ (x ∈ flattenNeed ned ∨ g.re ≤ x)) ∧
      (∀ x ∈ flattenNeed bot, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧
      (∀ p ∈ ops, ∃ a b d, p = Pole.con a b d) := by
  haveI : LibAt libRow := ⟨⟩
  obtain ⟨ops, e, K⟩ := wholePre_sem (libS := libRow) ned tar kon g g' bot kon' h hlt
  refine ⟨ops, e, ?_, K.re_le, K.regs, K.regsB, K.kind⟩
  obtain ⟨n, hn⟩ := K.gen
  rw [hn]

end Formalization.SkaModel.RunSpec
