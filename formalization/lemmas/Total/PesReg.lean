import lemmas.Total.PesGraph
import lemmas.Total.FinPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The registers of the tries of `+coerce-soft` (track TOT, run twenty-two, task 1, towards `PesMid`)

`+mono-try-call` (Hoon 7330; `monoTryLoop`) takes the noun of a register apart along a need: for a cell of the
need a block that tests the register (`%clq`, leaving to the block `fail` at an atom) and a block that fetches
the two halves into two new registers; for a register of the need a `%mov`.  It emits the blocks against the
direction of the jumps.

`Seg L0 e g g' src dfs` says of the blocks emitted between two states what `ChainExt` (`PesGraph.lean`) asks of
a chain: no parameter, jumps without arguments to `L0` or to the block emitted just before (`prevL`), every
register read is in `src` or defined by a block emitted LATER (a higher label, an earlier block on every path),
every register defined is in `dfs`, at one place.

`monoTryLoop_seg`: the blocks of the loop at the need `n` and the source `r` are a `Seg` that reads `r` only and
defines the registers of `n` and new ones; every register of `n` is defined.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- The labels of the blocks are below `bo-gen`. -/
def Lab (g : Comp.Gen TM) : Prop := ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo

/-- **The blocks emitted from `g` to `g'`**, on a chain towards `e` with the side exit `L0`. -/
structure Seg (L0 e : Nat) (g g' : Comp.Gen TM) (src dfs : Nat → Prop) : Prop where
  keep : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  cond : g'.cond = g.cond
  drop : g'.drop = g.drop
  lab : Lab g'
  shape : ∀ x b, g.bo ≤ x → HoonMap.get g'.blocks x = some b → b.par = [] ∧
    (∀ j ∈ getJmps b.fin, j.args = [] ∧ (j.there = L0 ∨ j.there = prevL L0 e x)) ∧
    ∀ r ∈ b.body.flatMap poleRegs ++ finRegs b.fin, r < g'.re
  reads : ∀ x b i r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → ReadAt b i r →
    src r ∨ ∃ y b', x < y ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b'
  defs : ∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ blockDefs b → dfs r
  uniq : ∀ (x : Nat) (b : Blob) (x' : Nat) (b' : Blob) (i i' : Nat) (op op' : Pole) (r : Nat), g.bo ≤ x → g.bo ≤ x' →
    HoonMap.get g'.blocks x = some b → HoonMap.get g'.blocks x' = some b' →
    b.body[i]? = some op → b'.body[i']? = some op' → aliasDst op = some r → aliasDst op' = some r → x = x' ∧ i = i'
  /-- every label from `L0` up to `bo-gen` is a block, if it was so before -/
  dense : (∀ x, L0 ≤ x → x < g.bo → (HoonMap.get g.blocks x).isSome = true) →
    ∀ x, L0 ≤ x → x < g'.bo → (HoonMap.get g'.blocks x).isSome = true

theorem Seg.refl {L0 e : Nat} {g : Comp.Gen TM} (hl : Lab g) (src dfs : Nat → Prop) : Seg L0 e g g src dfs :=
  ⟨fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, rfl, hl,
   fun x b hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b i r hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b r hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b x' b' i i' op op' r hx _ hb => absurd (hl x b hb) (Nat.not_lt.mpr hx), fun h => h⟩

theorem Seg.mono {L0 e : Nat} {g g' : Comp.Gen TM} {s d s' d' : Nat → Prop} (h : Seg L0 e g g' s d)
    (hs : ∀ r, s r → s' r) (hd : ∀ r, d r → d' r) : Seg L0 e g g' s' d' :=
  ⟨h.keep, h.bo, h.re, h.cond, h.drop, h.lab, h.shape,
   fun x b i r hx hb hr => (h.reads x b i r hx hb hr).imp (hs r) id,
   fun x b r hx hb hr => hd r (h.defs x b r hx hb hr), h.uniq, h.dense⟩

/-- **Two runs of blocks, one after the other.**  A source of the first run may be defined by a block of the
second (it is emitted later: above); the two runs define different registers. -/
theorem Seg.append {L0 e : Nat} {g g1 g2 : Comp.Gen TM} {s1 d1 s2 d2 s d : Nat → Prop}
    (h1 : Seg L0 e g g1 s1 d1) (h2 : Seg L0 e g1 g2 s2 d2)
    (hs1 : ∀ r, s1 r → s r ∨ ∃ y b', g1.bo ≤ y ∧ HoonMap.get g2.blocks y = some b' ∧ r ∈ blockDefs b')
    (hs2 : ∀ r, s2 r → s r) (hd1 : ∀ r, d1 r → d r) (hd2 : ∀ r, d2 r → d r)
    (hdis : ∀ r, d1 r → d2 r → False) : Seg L0 e g g2 s d := by
  have low : ∀ x b, x < g1.bo → HoonMap.get g2.blocks x = some b → HoonMap.get g1.blocks x = some b :=
    fun x b hx hb => by rw [← h2.keep x hx]; exact hb
  refine ⟨fun x hx => by rw [h2.keep x (Nat.lt_of_lt_of_le hx h1.bo), h1.keep x hx], Nat.le_trans h1.bo h2.bo,
    Nat.le_trans h1.re h2.re, h2.cond.trans h1.cond, h2.drop.trans h1.drop, h2.lab, ?_, ?_, ?_, ?_,
    fun hden => h2.dense (h1.dense hden)⟩
  · intro x b hx hb
    by_cases c : x < g1.bo
    · obtain ⟨p1, p2, p3⟩ := h1.shape x b hx (low x b c hb)
      exact ⟨p1, p2, fun r hr => Nat.lt_of_lt_of_le (p3 r hr) h2.re⟩
    · exact h2.shape x b (Nat.not_lt.mp c) hb
  · intro x b i r hx hb hr
    by_cases c : x < g1.bo
    · rcases h1.reads x b i r hx (low x b c hb) hr with h | ⟨y, b', hy, hb', hr'⟩
      · rcases hs1 r h with h' | ⟨y, b', hy, hb', hr'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨y, b', Nat.lt_of_lt_of_le c hy, hb', hr'⟩
      · exact Or.inr ⟨y, b', hy, by rw [h2.keep y (h1.lab y b' hb')]; exact hb', hr'⟩
    · rcases h2.reads x b i r (Nat.not_lt.mp c) hb hr with h | h
      · exact Or.inl (hs2 r h)
      · exact Or.inr h
  · intro x b r hx hb hr
    by_cases c : x < g1.bo
    · exact hd1 r (h1.defs x b r hx (low x b c hb) hr)
    · exact hd2 r (h2.defs x b r (Nat.not_lt.mp c) hb hr)
  · intro x b x' b' i i' op op' r hx hx' hb hb' hop hop' hd hd'
    by_cases c : x < g1.bo
    · by_cases c' : x' < g1.bo
      · exact h1.uniq x b x' b' i i' op op' r hx hx' (low x b c hb) (low x' b' c' hb') hop hop' hd hd'
      · exact (hdis r (h1.defs x b r hx (low x b c hb) (dst_mem hop hd))
          (h2.defs x' b' r (Nat.not_lt.mp c') hb' (dst_mem hop' hd'))).elim
    · by_cases c' : x' < g1.bo
      · exact (hdis r (h1.defs x' b' r hx' (low x' b' c' hb') (dst_mem hop' hd'))
          (h2.defs x b r (Nat.not_lt.mp c) hb (dst_mem hop hd))).elim
      · exact h2.uniq x b x' b' i i' op op' r (Nat.not_lt.mp c) (Nat.not_lt.mp c') hb hb' hop hop' hd hd'

/-! ## One block -/

theorem emit_eqL {g : Comp.Gen TM} (hd : g.drop = false) (b : Blob) :
    (emit b : CM TM Nat) g = some (g.bo, { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) := by
  have hd' : ¬ g.drop = true := by rw [hd]; exact Bool.false_ne_true
  simp [emit, oo, emir, hd', bind, StateT.bind, Pure.pure, StateT.pure]

theorem prevL_succ {L0 e x : Nat} (h : L0 < x) : prevL L0 e (x + 1) = x := by
  unfold prevL
  rw [if_neg (by omega)]
  omega

/-- **`+emit` of one block of the chain.** -/
theorem seg_emit {L0 e : Nat} {g g' : Comp.Gen TM} {b : Blob} {x : Nat} {src dfs : Nat → Prop}
    (hrun : (emit b : CM TM Nat) g = some (x, g')) (hd : g.drop = false) (hl : Lab g)
    (hpar : b.par = [])
    (hj : ∀ j ∈ getJmps b.fin, j.args = [] ∧ (j.there = L0 ∨ j.there = prevL L0 e g.bo))
    (hreg : ∀ r ∈ b.body.flatMap poleRegs ++ finRegs b.fin, r < g.re)
    (hrd : ∀ i r, ReadAt b i r → src r)
    (hdf : ∀ r ∈ blockDefs b, dfs r)
    (hu : ∀ (i i' : Nat) (op op' : Pole) (r : Nat), b.body[i]? = some op → b.body[i']? = some op' →
      aliasDst op = some r → aliasDst op' = some r → i = i') :
    x = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ HoonMap.get g'.blocks g.bo = some b ∧ Seg L0 e g g' src dfs := by
  rw [emit_eqL hd] at hrun
  cases hrun
  have hget : ∀ k, HoonMap.get (HoonMap.put g.blocks g.bo b) k = if k = g.bo then some b else HoonMap.get g.blocks k :=
    fun k => HoonMap.get_put _ _ _ _
  have new : ∀ k b', g.bo ≤ k → HoonMap.get (HoonMap.put g.blocks g.bo b) k = some b' → k = g.bo ∧ b' = b := by
    intro k b' hk hb'
    rw [hget] at hb'
    by_cases c : k = g.bo
    · rw [if_pos c] at hb'
      exact ⟨c, (Option.some.inj hb').symm⟩
    · rw [if_neg c] at hb'
      exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)
  refine ⟨rfl, rfl, rfl, by rw [hget, if_pos rfl],
    ⟨?_, Nat.le_succ _, Nat.le_refl _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk
    show HoonMap.get (HoonMap.put g.blocks g.bo b) k = _
    rw [hget, if_neg (Nat.ne_of_lt hk)]
  · intro k b' hb'
    have hb'' : HoonMap.get (HoonMap.put g.blocks g.bo b) k = some b' := hb'
    rw [hget] at hb''
    show k < g.bo + 1
    by_cases c : k = g.bo
    · omega
    · rw [if_neg c] at hb''
      exact Nat.lt_succ_of_lt (hl k b' hb'')
  · intro k b' hk hb'
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact ⟨hpar, hj, hreg⟩
  · intro k b' i r hk hb' hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact Or.inl (hrd i r hr)
  · intro k b' r hk hb' hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact hdf r hr
  · intro k b1 k' b2 i i' op op' r hk hk' hb1 hb2 hop hop' hd1 hd2
    obtain ⟨rfl, rfl⟩ := new k b1 hk hb1
    obtain ⟨rfl, rfl⟩ := new k' b2 hk' hb2
    exact ⟨rfl, hu i i' op op' r hop hop' hd1 hd2⟩
  · intro hden k hk hk'
    show (HoonMap.get (HoonMap.put g.blocks g.bo b) k).isSome = true
    rw [hget]
    by_cases c : k = g.bo
    · rw [if_pos c]; rfl
    · rw [if_neg c]
      exact hden k hk (by have hk2 : k < g.bo + 1 := hk'; omega)

/-! ## The ops of the blocks -/

theorem mem_erase_pair {s d r' : Nat} (hm : r' ∈ [s, d].erase d) : r' = s := by
  by_cases h : s = d
  · subst h
    have e : [s, s].erase s = [s] := by simp
    rw [e] at hm
    simpa using hm
  · have e : [s, d].erase d = [s] := by simp [List.erase_cons, h]
    rw [e] at hm
    simpa using hm

/-- A read of a block is a read of one of its ops or of its end. -/
theorem readAt_cases {b : Blob} {i r : Nat} (h : ReadAt b i r) :
    (∃ op ∈ b.body, r ∈ aliasReads op) ∨ r ∈ finRegs b.fin := by
  rcases h with h | ⟨_, h⟩
  · left
    cases hd : b.body.drop i with
    | nil => rw [hd] at h; exact absurd h List.not_mem_nil
    | cons a t =>
      rw [hd] at h
      exact ⟨a, List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self), h⟩
  · exact Or.inr h

/-- The ops that take the cell of `r` apart: its halves into `rh` and `rt`, and the noun itself into the
registers `X`. -/
def cellOps (r rh rt : Nat) (X : List Nat) : List Pole :=
  [Pole.hed r rh, Pole.tal r rt] ++ X.map (fun d => Pole.mov r d)

theorem cellOps_reads {r rh rt : Nat} {X : List Nat} {op : Pole} (h : op ∈ cellOps r rh rt X) {r' : Nat}
    (hr : r' ∈ aliasReads op) : r' = r := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with e1 | h
    · subst e1
      exact mem_erase_pair (s := r) (d := rh) hr
    · rcases List.mem_cons.mp h with e1 | h
      · subst e1
        exact mem_erase_pair (s := r) (d := rt) hr
      · exact absurd h List.not_mem_nil
  · obtain ⟨d, _, e1⟩ := List.mem_map.mp h
    subst e1
    exact mem_erase_pair (s := r) (d := d) hr

theorem movs_dst (r : Nat) : ∀ X : List Nat, (X.map (fun d => Pole.mov r d)).map aliasDst = X.map some
  | [] => rfl
  | d :: X => by
    show aliasDst (Pole.mov r d) :: (X.map (fun d => Pole.mov r d)).map aliasDst = some d :: X.map some
    rw [movs_dst r X]
    rfl

theorem cellOps_dst (r rh rt : Nat) (X : List Nat) :
    (cellOps r rh rt X).map aliasDst = ([rh, rt] ++ X).map some := by
  unfold cellOps
  rw [List.map_append, List.map_append, movs_dst]
  rfl

theorem filterMap_of_map : ∀ {l : List Pole} {D : List Nat}, l.map aliasDst = D.map some → l.filterMap aliasDst = D
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, d :: D, h => by
    have h' : aliasDst a :: l.map aliasDst = some d :: D.map some := h
    injection h' with h1 h2
    simp [List.filterMap_cons, h1, filterMap_of_map h2]

/-- The ops of a list whose destinations are distinct define a register at one place. -/
theorem dst_idx {l : List Pole} {D : List Nat} (h : l.map aliasDst = D.map some) (hn : D.Nodup) :
    ∀ (i i' : Nat) (op op' : Pole) (r : Nat), l[i]? = some op → l[i']? = some op' →
      aliasDst op = some r → aliasDst op' = some r → i = i' := by
  intro i i' op op' r hop hop' hd hd'
  have key : ∀ (k : Nat) (o : Pole), l[k]? = some o → aliasDst o = some r → D[k]? = some r := by
    intro k o ho hdo
    have e1 : (l.map aliasDst)[k]? = some (some r) := by
      rw [List.getElem?_map, ho]
      exact congrArg some hdo
    rw [h, List.getElem?_map] at e1
    cases hk : D[k]? with
    | none => rw [hk] at e1; cases e1
    | some v =>
      rw [hk] at e1
      have e2 : some (some v) = some (some r) := e1
      injection e2 with e3
  exact nodup_idx hn i i' r (key i op hop hd) (key i' op' hop' hd')

theorem cellOps_regs {r rh rt : Nat} {X : List Nat} {x : Nat} (h : x ∈ (cellOps r rh rt X).flatMap poleRegs) :
    x = r ∨ x = rh ∨ x = rt ∨ x ∈ X := by
  obtain ⟨op, hop, hx⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hop with h1 | h1
  · rcases List.mem_cons.mp h1 with e1 | h1
    · subst e1
      have hx' : x ∈ [r, rh] := hx
      rcases List.mem_cons.mp hx' with e2 | hx'
      · exact Or.inl e2
      · exact Or.inr (Or.inl (List.mem_singleton.mp hx'))
    · rcases List.mem_cons.mp h1 with e1 | h1
      · subst e1
        have hx' : x ∈ [r, rt] := hx
        rcases List.mem_cons.mp hx' with e2 | hx'
        · exact Or.inl e2
        · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hx')))
      · exact absurd h1 List.not_mem_nil
  · obtain ⟨d, hd, e1⟩ := List.mem_map.mp h1
    subst e1
    have hx' : x ∈ [r, d] := hx
    rcases List.mem_cons.mp hx' with e2 | hx'
    · exact Or.inl e2
    · rw [List.mem_singleton.mp hx']
      exact Or.inr (Or.inr (Or.inr hd))

/-! ## The blocks of a cell of the need -/

/-- **The two blocks of a cell** behind the blocks of its halves: the tail's (`A`), then the head's (`B`), the
block that fetches the halves (and moves the noun into the registers `X`), the block that tests the cell. -/
theorem cell_seg {L0 e K : Nat} {g g2 g3 g4 g5 g6 : Comp.Gen TM} {r os o' oh : Nat} {h t : Need} {X : List Nat}
    (hd : g.drop = false) (hL : L0 < g.bo) (hre : K ≤ g.re) (hr : r < g.re)
    (e2b : g2.bo = g.bo) (e2k : g2.blocks = g.blocks) (e2c : g2.cond = g.cond) (e2d : g2.drop = g.drop)
    (e2r : g2.re = g.re + 2)
    (A : Seg L0 e g2 g3 (· = g.re) (fun a => a ∈ flattenNeed t ∨ (g2.re ≤ a ∧ a < g3.re)))
    (B : Seg L0 e g3 g4 (· = g.re + 1) (fun a => a ∈ flattenNeed h ∨ (g3.re ≤ a ∧ a < g4.re)))
    (hoh : oh = prevL L0 e g4.bo)
    (hos : (emit ⟨[], cellOps r (g.re + 1) g.re X, Termin.hop (jmp0 oh)⟩ : CM TM Nat) g4 = some (os, g5))
    (hcl : (emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 L0)⟩ : CM TM Nat) g5 = some (o', g6))
    (hX : ∀ d ∈ X, d < K) (hXn : X.Nodup) (hh : ∀ a ∈ flattenNeed h, a < K) (ht : ∀ a ∈ flattenNeed t, a < K)
    (hXh : ∀ a ∈ X, a ∉ flattenNeed h) (hXt : ∀ a ∈ X, a ∉ flattenNeed t)
    (hht : ∀ a ∈ flattenNeed h, a ∉ flattenNeed t)
    (ct : ∀ a ∈ flattenNeed t, ∃ x b, g2.bo ≤ x ∧ HoonMap.get g3.blocks x = some b ∧ a ∈ blockDefs b)
    (ch : ∀ a ∈ flattenNeed h, ∃ x b, g3.bo ≤ x ∧ HoonMap.get g4.blocks x = some b ∧ a ∈ blockDefs b) :
    Seg L0 e g g6 (· = r)
        (fun a => (a ∈ X ∨ a ∈ flattenNeed h ∨ a ∈ flattenNeed t) ∨ (g.re ≤ a ∧ a < g6.re)) ∧
      o' = prevL L0 e g6.bo ∧
      (∀ a, (a ∈ X ∨ a ∈ flattenNeed h ∨ a ∈ flattenNeed t) →
        ∃ x b, g.bo ≤ x ∧ HoonMap.get g6.blocks x = some b ∧ a ∈ blockDefs b) ∧ g.bo < g6.bo := by
  have hd4 : g4.drop = false := by rw [B.drop, A.drop, e2d, hd]
  have hb3 : g.bo ≤ g3.bo := by have := A.bo; omega
  have hb34 : g3.bo ≤ g4.bo := B.bo
  have hr3 : g.re + 2 ≤ g3.re := by have := A.re; omega
  have hr4 : g3.re ≤ g4.re := B.re
  have hosd : blockDefs ⟨[], cellOps r (g.re + 1) g.re X, Termin.hop (jmp0 oh)⟩ = [g.re + 1, g.re] ++ X := by
    show [] ++ (cellOps r (g.re + 1) g.re X).filterMap aliasDst = _
    rw [List.nil_append, filterMap_of_map (cellOps_dst r (g.re + 1) g.re X)]
  have hnd : ([g.re + 1, g.re] ++ X).Nodup := by
    show ((g.re + 1) :: g.re :: X).Nodup
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hXn⟩⟩
    · rcases List.mem_cons.mp hm with h1 | h1
      · omega
      · have := hX _ h1; omega
    · have := hX _ hm; omega
  -- the block that fetches the halves
  obtain ⟨eos, ebo5, ere5, eget5, C⟩ := seg_emit (L0 := L0) (e := e) (src := (· = r))
    (dfs := fun a => a = g.re + 1 ∨ a = g.re ∨ a ∈ X) hos hd4 B.lab rfl
    (by intro j hj
        have hj' : j = jmp0 oh := by simpa [getJmps] using hj
        subst hj'
        exact ⟨rfl, Or.inr hoh⟩)
    (by intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases cellOps_regs hx with e1 | e1 | e1 | hx
          · omega
          · omega
          · omega
          · have := hX x hx; omega
        · have hx' : x ∈ ([] : List Nat) := hx
          exact absurd hx' List.not_mem_nil)
    (by intro i r' hrd
        rcases readAt_cases hrd with ⟨op, hop, hr'⟩ | hfin
        · exact cellOps_reads hop hr'
        · have hx' : r' ∈ ([] : List Nat) := hfin
          exact absurd hx' List.not_mem_nil)
    (by intro a ha
        rw [hosd] at ha
        rcases List.mem_cons.mp ha with h1 | ha
        · exact Or.inl h1
        · rcases List.mem_cons.mp ha with h1 | ha
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ha))
    (dst_idx (cellOps_dst r (g.re + 1) g.re X) hnd)
  -- the block that tests the cell
  have hd5 : g5.drop = false := by rw [C.drop, hd4]
  obtain ⟨eo', ebo6, ere6, eget6, D⟩ := seg_emit (L0 := L0) (e := e) (src := (· = r))
    (dfs := fun _ => False) hcl hd5 C.lab rfl
    (by intro j hj
        have hj' : j = jmp0 os ∨ j = jmp0 L0 := by simpa [getJmps] using hj
        rcases hj' with e1 | e1
        · subst e1
          refine ⟨rfl, Or.inr ?_⟩
          show os = prevL L0 e g5.bo
          rw [eos, ebo5, prevL_succ (by omega)]
        · subst e1
          exact ⟨rfl, Or.inl rfl⟩)
    (by intro x hx
        have hx' : x ∈ [r] := hx
        rw [List.mem_singleton.mp hx']
        omega)
    (by intro i r' hrd
        rcases readAt_cases hrd with ⟨op, hop, hr'⟩ | hfin
        · exact absurd hop List.not_mem_nil
        · have hx' : r' ∈ [r] := hfin
          exact List.mem_singleton.mp hx')
    (by intro a ha
        have ha' : a ∈ ([] : List Nat) := ha
        exact absurd ha' List.not_mem_nil)
    (by intro i i' op op' r' hop
        have hop' : ([] : List Pole)[i]? = some op := hop
        simp at hop')
  have hos6 : HoonMap.get g6.blocks g4.bo = some ⟨[], cellOps r (g.re + 1) g.re X, Termin.hop (jmp0 oh)⟩ := by
    rw [D.keep g4.bo (by omega)]
    exact eget5
  have CD : Seg L0 e g4 g6 (· = r) (fun a => a = g.re + 1 ∨ a = g.re ∨ a ∈ X) :=
    C.append D (fun a ha => Or.inl ha) (fun a ha => ha) (fun a ha => ha) (fun a ha => ha.elim) (fun a _ ha => ha)
  have BCD : Seg L0 e g3 g6 (· = r)
      (fun a => (a ∈ flattenNeed h ∨ (g3.re ≤ a ∧ a < g4.re)) ∨ (a = g.re + 1 ∨ a = g.re ∨ a ∈ X)) :=
    B.append CD
      (fun a ha => Or.inr ⟨g4.bo, _, Nat.le_refl _, hos6, by rw [hosd, ha]; exact List.mem_cons_self⟩)
      (fun a ha => ha) (fun a ha => Or.inl ha) (fun a ha => Or.inr ha)
      (by intro a h1 h2
          rcases h1 with h1 | h1
          · have := hh a h1
            rcases h2 with h2 | h2 | h2
            · omega
            · omega
            · exact hXh a h2 h1
          · rcases h2 with h2 | h2 | h2
            · omega
            · omega
            · have := hX a h2; omega)
  have ABCD : Seg L0 e g2 g6 (· = r)
      (fun a => (a ∈ flattenNeed t ∨ (g2.re ≤ a ∧ a < g3.re)) ∨
        ((a ∈ flattenNeed h ∨ (g3.re ≤ a ∧ a < g4.re)) ∨ (a = g.re + 1 ∨ a = g.re ∨ a ∈ X))) :=
    A.append BCD
      (fun a ha => Or.inr ⟨g4.bo, _, hb34, hos6, by
        rw [hosd, ha]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
      (fun a ha => ha) (fun a ha => Or.inl ha) (fun a ha => Or.inr ha)
      (by intro a h1 h2
          rcases h1 with h1 | h1
          · have := ht a h1
            rcases h2 with (h2 | h2) | h2 | h2 | h2
            · exact hht a h2 h1
            · omega
            · omega
            · omega
            · exact hXt a h2 h1
          · rcases h2 with (h2 | h2) | h2 | h2 | h2
            · have := hh a h2; omega
            · omega
            · omega
            · omega
            · have := hX a h2; omega)
  refine ⟨⟨fun x hx => by rw [ABCD.keep x (by rw [e2b]; exact hx), e2k], by rw [← e2b]; exact ABCD.bo,
      by have := ABCD.re; omega, ABCD.cond.trans e2c, ABCD.drop.trans e2d, ABCD.lab,
      fun x b hx hb => ABCD.shape x b (by rw [e2b]; exact hx) hb,
      fun x b i r' hx hb hrd => ABCD.reads x b i r' (by rw [e2b]; exact hx) hb hrd,
      fun x b a hx hb ha => ?_,
      fun x b x' b' i i' op op' r' hx hx' =>
        ABCD.uniq x b x' b' i i' op op' r' (by rw [e2b]; exact hx) (by rw [e2b]; exact hx'),
      fun hden => ABCD.dense (fun x hx hx' => by rw [e2k]; exact hden x hx (by rw [← e2b]; exact hx'))⟩,
    ?_, ?_, by omega⟩
  · have h0 := ABCD.defs x b a (by rw [e2b]; exact hx) hb ha
    rcases h0 with (h1 | h1) | (h1 | h1) | h1 | h1 | h1
    · exact Or.inl (Or.inr (Or.inr h1))
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (Or.inl h1)
  · rw [eo', ebo6, prevL_succ (by omega)]
  · intro a ha
    rcases ha with ha | ha | ha
    · exact ⟨g4.bo, _, by omega, hos6, by
        rw [hosd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)⟩
    · obtain ⟨x, b, hx, hb, hab⟩ := ch a ha
      exact ⟨x, b, by omega, by rw [CD.keep x (B.lab x b hb)]; exact hb, hab⟩
    · obtain ⟨x, b, hx, hb, hab⟩ := ct a ha
      exact ⟨x, b, by omega, by rw [BCD.keep x (A.lab x b hb)]; exact hb, hab⟩

/-! ## The loop of `+mono-try-call` -/

/-- **The blocks of `+mono-try-call`** at the need `n` and the source `r`, towards the block emitted last (or
`e`), with the side exit `L0`: they read `r` only, define the registers of `n` and new ones, each at one place,
and every register of `n` is defined. -/
theorem monoTryLoop_seg {L0 e K : Nat} : ∀ (n : Need) (r o : Nat) (g : Comp.Gen TM) (o' : Nat) (g' : Comp.Gen TM),
    (monoTryLoop L0 n r o : CM TM Nat) g = some (o', g') →
    g.drop = false → Lab g → L0 < g.bo → o = prevL L0 e g.bo →
    (flattenNeed n).Nodup → (∀ x ∈ flattenNeed n, x < K) → K ≤ g.re → r < g.re →
    Seg L0 e g g' (· = r) (fun a => a ∈ flattenNeed n ∨ (g.re ≤ a ∧ a < g'.re)) ∧ o' = prevL L0 e g'.bo ∧
      (∀ a ∈ flattenNeed n, ∃ x b, g.bo ≤ x ∧ HoonMap.get g'.blocks x = some b ∧ a ∈ blockDefs b) ∧
      (n ≠ Need.none → g.bo < g'.bo) := by
  intro n
  induction n with
  | none =>
    intro r o g o' g' hrun hd hl hL ho hn hK hre hr
    have e1 : some (o, g) = some (o', g') := hrun
    cases e1
    exact ⟨Seg.refl hl _ _, ho, fun a ha => absurd ha List.not_mem_nil, fun h => absurd rfl h⟩
  | lax gg rr h t _ _ =>
    intro r o g o' g' hrun
    have e1 : (none : Option (Nat × Comp.Gen TM)) = some (o', g') := hrun
    cases e1
  | this rn =>
    intro r o g o' g' hrun hd hl hL ho hn hK hre hr
    have hrn : rn < K := hK rn List.mem_cons_self
    by_cases c : r = rn
    · have e1 : (monoTryLoop L0 (Need.this rn) r o : CM TM Nat) g = none := by simp [monoTryLoop, c, crashM]
      rw [e1] at hrun
      cases hrun
    · have e1 : (monoTryLoop L0 (Need.this rn) r o : CM TM Nat) g =
          (emit ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩ : CM TM Nat) g := by
        simp [monoTryLoop, c]
      rw [e1] at hrun
      obtain ⟨ex, ebo, ere, eget, sg⟩ := seg_emit (L0 := L0) (e := e) (src := (· = r))
        (dfs := fun a => a ∈ flattenNeed (Need.this rn) ∨ (g.re ≤ a ∧ a < g'.re)) hrun hd hl rfl
        (by intro j hj
            have hj' : j = jmp0 o := by simpa [getJmps] using hj
            subst hj'
            exact ⟨rfl, Or.inr ho⟩)
        (by intro x hx
            have hx' : x ∈ [r, rn] := hx
            rcases List.mem_cons.mp hx' with e2 | hx'
            · omega
            · have := List.mem_singleton.mp hx'; omega)
        (by intro i r' hrd
            rcases readAt_cases hrd with ⟨op, hop, hr'⟩ | hfin
            · have e2 : op = Pole.mov r rn := List.mem_singleton.mp hop
              subst e2
              exact mem_erase_pair (s := r) (d := rn) hr'
            · have hx' : r' ∈ ([] : List Nat) := hfin
              exact absurd hx' List.not_mem_nil)
        (by intro a ha
            have ha' : a ∈ [rn] := ha
            exact Or.inl ha')
        (dst_idx (l := [Pole.mov r rn]) (D := [rn]) rfl ((by simp : [rn].Nodup)))
      refine ⟨sg, by rw [ex, ebo, prevL_succ hL], fun a ha => ?_, fun _ => by rw [ebo]; omega⟩
      exact ⟨g.bo, _, Nat.le_refl _, eget, by
        have ha' : a ∈ [rn] := ha
        exact ha'⟩
  | pair h t ihh iht =>
    intro r o g o' g' hrun hd hl hL ho hn hK hre hr
    simp only [monoTryLoop] at hrun
    obtain ⟨rt, ga, e1, hrun⟩ := bindO_some hrun
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Comp.Gen TM)) = some (rt, ga) := e1
    cases e1'
    obtain ⟨rh, gb, e2, hrun⟩ := bindO_some hrun
    have e2' : some (g.re + 1, ({ ({ g with re := g.re + 1 } : Comp.Gen TM) with re := g.re + 1 + 1 } : Comp.Gen TM)) =
        some (rh, gb) := e2
    cases e2'
    obtain ⟨ot, g3, e3, hrun⟩ := bindO_some hrun
    obtain ⟨oh, g4, e4, hrun⟩ := bindO_some hrun
    obtain ⟨os, g5, e5, hrun⟩ := bindO_some hrun
    have hnd : (flattenNeed h ++ flattenNeed t).Nodup := hn
    obtain ⟨nh, nt, hdis⟩ := List.nodup_append.mp hnd
    have hKh : ∀ x ∈ flattenNeed h, x < K := fun x hx => hK x (List.mem_append_left _ hx)
    have hKt : ∀ x ∈ flattenNeed t, x < K := fun x hx => hK x (List.mem_append_right _ hx)
    obtain ⟨A, hot, ct, -⟩ := iht g.re o _ ot g3 e3 hd hl hL ho nt hKt
      (by show K ≤ g.re + 1 + 1; omega) (by show g.re < g.re + 1 + 1; omega)
    obtain ⟨B, hoh, ch, -⟩ := ihh (g.re + 1) ot g3 oh g4 e4 (A.drop.trans hd) A.lab (Nat.lt_of_lt_of_le hL A.bo) hot
      nh hKh (by have := A.re; have e9 : g.re + 1 + 1 ≤ g3.re := this; omega)
      (by have := A.re; have e9 : g.re + 1 + 1 ≤ g3.re := this; omega)
    have e5' : (emit ⟨[], cellOps r (g.re + 1) g.re [], Termin.hop (jmp0 oh)⟩ : CM TM Nat) g4 = some (os, g5) := e5
    obtain ⟨S, ho', cov, hlt⟩ := cell_seg (K := K) (X := [])
      (g2 := ({ ({ g with re := g.re + 1 } : Comp.Gen TM) with re := g.re + 1 + 1 } : Comp.Gen TM)) hd hL hre hr rfl rfl rfl rfl rfl A B hoh e5' hrun
      (fun d hd => absurd hd List.not_mem_nil) List.nodup_nil hKh hKt
      (fun a ha => absurd ha List.not_mem_nil) (fun a ha => absurd ha List.not_mem_nil)
      (fun a ha hb => hdis a ha a hb rfl) ct ch
    refine ⟨S.mono (fun _ h => h) (fun a ha => ?_), ho', fun a ha => ?_, fun _ => hlt⟩
    · rcases ha with (h1 | h1 | h1) | h1
      · exact absurd h1 List.not_mem_nil
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inl (List.mem_append_right _ h1)
      · exact Or.inr h1
    · rcases List.mem_append.mp ha with h1 | h1
      · exact cov a (Or.inr (Or.inl h1))
      · exact cov a (Or.inr (Or.inr h1))
  | both rn h t ihh iht =>
    intro r o g o' g' hrun hd hl hL ho hn hK hre hr
    simp only [monoTryLoop] at hrun
    obtain ⟨rt, ga, e1, hrun⟩ := bindO_some hrun
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Comp.Gen TM)) = some (rt, ga) := e1
    cases e1'
    obtain ⟨rh, gb, e2, hrun⟩ := bindO_some hrun
    have e2' : some (g.re + 1, ({ ({ g with re := g.re + 1 } : Comp.Gen TM) with re := g.re + 1 + 1 } : Comp.Gen TM)) =
        some (rh, gb) := e2
    cases e2'
    obtain ⟨ot, g3, e3, hrun⟩ := bindO_some hrun
    obtain ⟨oh, g4, e4, hrun⟩ := bindO_some hrun
    have hrn : rn < K := hK rn List.mem_cons_self
    by_cases c : r = rn
    · rw [if_pos c] at hrun
      have e9 : (none : Option (Nat × Comp.Gen TM)) = some (o', g') := hrun
      cases e9
    rw [if_neg c] at hrun
    obtain ⟨os, g5, e5, hrun⟩ := bindO_some hrun
    have hn' : (rn :: (flattenNeed h ++ flattenNeed t)).Nodup := hn
    obtain ⟨hrn', hnd⟩ := List.nodup_cons.mp hn'
    obtain ⟨nh, nt, hdis⟩ := List.nodup_append.mp hnd
    have hKh : ∀ x ∈ flattenNeed h, x < K := fun x hx =>
      hK x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    have hKt : ∀ x ∈ flattenNeed t, x < K := fun x hx =>
      hK x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    obtain ⟨A, hot, ct, -⟩ := iht g.re o _ ot g3 e3 hd hl hL ho nt hKt
      (by show K ≤ g.re + 1 + 1; omega) (by show g.re < g.re + 1 + 1; omega)
    obtain ⟨B, hoh, ch, -⟩ := ihh (g.re + 1) ot g3 oh g4 e4 (A.drop.trans hd) A.lab (Nat.lt_of_lt_of_le hL A.bo) hot
      nh hKh (by have := A.re; have e9 : g.re + 1 + 1 ≤ g3.re := this; omega)
      (by have := A.re; have e9 : g.re + 1 + 1 ≤ g3.re := this; omega)
    have e5' : (emit ⟨[], cellOps r (g.re + 1) g.re [rn], Termin.hop (jmp0 oh)⟩ : CM TM Nat) g4 = some (os, g5) := e5
    obtain ⟨S, ho', cov, hlt⟩ := cell_seg (K := K) (X := [rn])
      (g2 := ({ ({ g with re := g.re + 1 } : Comp.Gen TM) with re := g.re + 1 + 1 } : Comp.Gen TM)) hd hL hre hr rfl rfl rfl rfl rfl A B hoh e5' hrun
      (fun d hd => by rw [List.mem_singleton.mp hd]; exact hrn) ((by simp : [rn].Nodup)) hKh hKt
      (fun a ha hb => hrn' (by rw [← List.mem_singleton.mp ha]; exact List.mem_append_left _ hb))
      (fun a ha hb => hrn' (by rw [← List.mem_singleton.mp ha]; exact List.mem_append_right _ hb))
      (fun a ha hb => hdis a ha a hb rfl) ct ch
    refine ⟨S.mono (fun _ h => h) (fun a ha => ?_), ho', fun a ha => ?_, fun _ => hlt⟩
    · rcases ha with (h1 | h1 | h1) | h1
      · exact Or.inl (by rw [List.mem_singleton.mp h1]; exact List.mem_cons_self)
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h1))
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h1))
      · exact Or.inr h1
    · have ha' : a ∈ rn :: (flattenNeed h ++ flattenNeed t) := ha
      rcases List.mem_cons.mp ha' with h1 | h1
      · exact cov a (Or.inl (by rw [h1]; exact List.mem_singleton.mpr rfl))
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact cov a (Or.inr (Or.inl h2))
        · exact cov a (Or.inr (Or.inr h2))

end Formalization.SkaModel.Total
