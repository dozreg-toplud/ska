import lemmas.Total.PesReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Regions of emitted blocks with scopes (track TOT, run twenty-four, task 1)

The blocks that `+soft-emit` adds on the free path (the pessimized call, `fail0`, the blocks of `+soft-walk-emit`,
the chain of the tries) are emitted one after the other, and every jump of a new block goes to a LOWER label.
`Reg B lo0 g g' lo T Src ASrc Dfs` states the local facts of the blocks emitted from `g` to `g'` in a form that
is kept when two runs of blocks are put one after the other (`Reg.app`), and that one emitted block has
(`reg_emit`).

`lo y` is the SCOPE of the definitions of the block `y`: they are available at the new blocks `x` with
`lo y ≤ x < y`.  A jump from `x` to `t` passes no block `y` (`t < y < x`) whose scope holds `t` (clause `jmp`),
so what is in scope at `t` is in scope at `x` or defined by `x`: the local form of the clause `first`
(`GAvail.lean`) follows without walking paths.  A register that a block reads is a parameter, defined by an
earlier op, a source (`Src`), or defined by a block above in whose scope the block is (clause `read`).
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

/-- **The blocks emitted from `g` to `g'`** (see the head of the file).  `B`: a bound below the parameters and
the registers passed that are no sources; `lo0`: a bound below the scopes; `T`: the targets; `Src`: the registers
read from outside; `ASrc`: the registers passed from outside; `Dfs`: the registers defined. -/
structure Reg (B lo0 : Nat) (g g' : Comp.Gen TM) (lo : Nat → Nat) (T : Nat → Prop) (Src : Nat → Nat → Prop)
    (ASrc Dfs : Nat → Prop) : Prop where
  keep : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  cond : g'.cond = g.cond
  drop : g'.drop = g.drop
  lab : Lab g'
  jmp : ∀ x b j, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin →
    j.there < x ∧ T j.there ∧ ∀ y, g.bo ≤ y → j.there < y → y < x → j.there < lo y
  lob : ∀ y, g.bo ≤ y → y < g'.bo → lo0 ≤ lo y
  read : ∀ x b i r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → ReadAt b i r →
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ Src x r ∨
      ∃ y b', x < y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b'
  defs : ∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ blockDefs b → Dfs r
  dnd : ∀ x b, g.bo ≤ x → HoonMap.get g'.blocks x = some b → (blockDefs b).Nodup
  ddis : ∀ x b x' b' r, g.bo ≤ x → g.bo ≤ x' → HoonMap.get g'.blocks x = some b →
    HoonMap.get g'.blocks x' = some b' → r ∈ blockDefs b → r ∈ blockDefs b' → x = x'
  par : ∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ b.par → B ≤ r
  arg : ∀ x b j r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    ASrc r ∨ (B ≤ r ∧ ∃ y b', g.bo ≤ y ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ b'.body.filterMap aliasDst)
  arity : ∀ x b j b2, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin →
    HoonMap.get g'.blocks j.there = some b2 → j.args.length = b2.par.length
  two : ∀ x b j, g.bo ≤ x → HoonMap.get g'.blocks x = some b → twoWay b.fin = true → j ∈ getJmps b.fin →
    j.args = []
  regs : ∀ x b, g.bo ≤ x → HoonMap.get g'.blocks x = some b →
    ∀ r ∈ b.par ++ (b.body.flatMap poleRegs ++ finRegs b.fin), r < g'.re
  /-- (run twenty-five, for the census of `+soft-done`) no jump of an emitted block passes `~` -/
  nn : ∀ x b j, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → Option.none ∉ j.args

theorem Reg.refl {B lo0 : Nat} {g : Comp.Gen TM} (hl : Lab g) (lo : Nat → Nat) (T : Nat → Prop)
    (Src : Nat → Nat → Prop) (ASrc Dfs : Nat → Prop) :
    Reg B lo0 g g lo T Src ASrc Dfs :=
  ⟨fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, rfl, hl,
   fun x b j hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun y hy hy' => absurd hy' (Nat.not_lt.mpr hy),
   fun x b i r hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b r hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b x' b' r hx _ hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b r hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b j r hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b j b2 hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b j hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx),
   fun x b j hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx)⟩

theorem Reg.mono {B lo0 lo0' : Nat} {g g' : Comp.Gen TM} {lo : Nat → Nat} {T A D T' A' D' : Nat → Prop}
    {S S' : Nat → Nat → Prop}
    (h : Reg B lo0 g g' lo T S A D) (hlo : lo0' ≤ lo0) (hT : ∀ r, T r → T' r)
    (hS : ∀ x r, g.bo ≤ x → S x r → S' x r)
    (hA : ∀ r, A r → A' r) (hD : ∀ r, D r → D' r) : Reg B lo0' g g' lo T' S' A' D' :=
  ⟨h.keep, h.bo, h.re, h.cond, h.drop, h.lab,
   fun x b j hx hb hj => ⟨(h.jmp x b j hx hb hj).1, hT _ (h.jmp x b j hx hb hj).2.1, (h.jmp x b j hx hb hj).2.2⟩,
   fun y hy hy' => Nat.le_trans hlo (h.lob y hy hy'),
   fun x b i r hx hb hr => (h.read x b i r hx hb hr).imp id (Or.imp id (Or.imp (hS x r hx) id)),
   fun x b r hx hb hr => hD r (h.defs x b r hx hb hr), h.dnd, h.ddis, h.par,
   fun x b j r hx hb hj hr => (h.arg x b j r hx hb hj hr).imp (hA r) id, h.arity, h.two, h.regs, h.nn⟩

/-- **Two runs of blocks, one after the other.** -/
theorem Reg.app {B lo0 : Nat} {g g1 g2 : Comp.Gen TM} {lo1 lo2 : Nat → Nat}
    {T1 A1 D1 T2 A2 D2 T A D : Nat → Prop} {S1 S2 S : Nat → Nat → Prop}
    (h1 : Reg B lo0 g g1 lo1 T1 S1 A1 D1) (h2 : Reg B lo0 g1 g2 lo2 T2 S2 A2 D2)
    (hT1 : ∀ t, T1 t → T t) (hT2 : ∀ t, T2 t → T t)
    (hcross : ∀ x b j, g1.bo ≤ x → HoonMap.get g2.blocks x = some b → j ∈ getJmps b.fin →
      ∀ y, g.bo ≤ y → y < g1.bo → j.there < y → j.there < lo1 y)
    (hs1 : ∀ x r, g.bo ≤ x → x < g1.bo → S1 x r → S x r ∨
      ∃ y b', g1.bo ≤ y ∧ lo2 y ≤ x ∧ HoonMap.get g2.blocks y = some b' ∧ r ∈ blockDefs b')
    (hs2 : ∀ x r, g1.bo ≤ x → S2 x r → S x r)
    (ha1 : ∀ r, A1 r → A r ∨
      (B ≤ r ∧ ∃ y b', g1.bo ≤ y ∧ HoonMap.get g2.blocks y = some b' ∧ r ∈ b'.body.filterMap aliasDst))
    (ha2 : ∀ r, A2 r → A r)
    (hd1 : ∀ r, D1 r → D r) (hd2 : ∀ r, D2 r → D r) (hdis : ∀ r, D1 r → D2 r → False) :
    Reg B lo0 g g2 (fun y => if y < g1.bo then lo1 y else lo2 y) T S A D := by
  have low : ∀ x b, x < g1.bo → HoonMap.get g2.blocks x = some b → HoonMap.get g1.blocks x = some b :=
    fun x b hx hb => by rw [← h2.keep x hx]; exact hb
  have up : ∀ x b, HoonMap.get g1.blocks x = some b → HoonMap.get g2.blocks x = some b :=
    fun x b hb => by rw [h2.keep x (h1.lab x b hb)]; exact hb
  have hb01 := h1.bo
  refine ⟨fun x hx => by rw [h2.keep x (Nat.lt_of_lt_of_le hx h1.bo), h1.keep x hx], Nat.le_trans h1.bo h2.bo,
    Nat.le_trans h1.re h2.re, h2.cond.trans h1.cond, h2.drop.trans h1.drop, h2.lab,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x b j hx hb hj
    by_cases c : x < g1.bo
    · obtain ⟨a1, a2, a3⟩ := h1.jmp x b j hx (low x b c hb) hj
      refine ⟨a1, hT1 _ a2, fun y hy h1' h2' => ?_⟩
      show j.there < (if y < g1.bo then lo1 y else lo2 y)
      rw [if_pos (by omega)]
      exact a3 y hy h1' h2'
    · obtain ⟨a1, a2, a3⟩ := h2.jmp x b j (by omega) hb hj
      refine ⟨a1, hT2 _ a2, fun y hy h1' h2' => ?_⟩
      show j.there < (if y < g1.bo then lo1 y else lo2 y)
      by_cases c' : y < g1.bo
      · rw [if_pos c']; exact hcross x b j (by omega) hb hj y hy c' h1'
      · rw [if_neg c']; exact a3 y (by omega) h1' h2'
  · intro y hy hy'
    show lo0 ≤ (if y < g1.bo then lo1 y else lo2 y)
    by_cases c : y < g1.bo
    · rw [if_pos c]; exact h1.lob y hy c
    · rw [if_neg c]; exact h2.lob y (by omega) hy'
  · intro x b i r hx hb hr
    by_cases c : x < g1.bo
    · rcases h1.read x b i r hx (low x b c hb) hr with a | a | a | ⟨y, b', hy1, hy2, hy3, hy4⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · rcases hs1 x r hx c a with a | ⟨y, b', hy1, hy2, hy3, hy4⟩
        · exact Or.inr (Or.inr (Or.inl a))
        · refine Or.inr (Or.inr (Or.inr ⟨y, b', by omega, ?_, hy3, hy4⟩))
          show (if y < g1.bo then lo1 y else lo2 y) ≤ x
          rw [if_neg (by omega)]; exact hy2
      · refine Or.inr (Or.inr (Or.inr ⟨y, b', hy1, ?_, up y b' hy3, hy4⟩))
        show (if y < g1.bo then lo1 y else lo2 y) ≤ x
        rw [if_pos (h1.lab y b' hy3)]; exact hy2
    · rcases h2.read x b i r (by omega) hb hr with a | a | a | ⟨y, b', hy1, hy2, hy3, hy4⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl (hs2 x r (by omega) a)))
      · refine Or.inr (Or.inr (Or.inr ⟨y, b', hy1, ?_, hy3, hy4⟩))
        show (if y < g1.bo then lo1 y else lo2 y) ≤ x
        rw [if_neg (by omega)]; exact hy2
  · intro x b r hx hb hr
    by_cases c : x < g1.bo
    · exact hd1 r (h1.defs x b r hx (low x b c hb) hr)
    · exact hd2 r (h2.defs x b r (by omega) hb hr)
  · intro x b hx hb
    by_cases c : x < g1.bo
    · exact h1.dnd x b hx (low x b c hb)
    · exact h2.dnd x b (by omega) hb
  · intro x b x' b' r hx hx' hb hb' hr hr'
    by_cases c : x < g1.bo
    · by_cases c' : x' < g1.bo
      · exact h1.ddis x b x' b' r hx hx' (low x b c hb) (low x' b' c' hb') hr hr'
      · exact (hdis r (h1.defs x b r hx (low x b c hb) hr) (h2.defs x' b' r (by omega) hb' hr')).elim
    · by_cases c' : x' < g1.bo
      · exact (hdis r (h1.defs x' b' r hx' (low x' b' c' hb') hr') (h2.defs x b r (by omega) hb hr)).elim
      · exact h2.ddis x b x' b' r (by omega) (by omega) hb hb' hr hr'
  · intro x b r hx hb hr
    by_cases c : x < g1.bo
    · exact h1.par x b r hx (low x b c hb) hr
    · exact h2.par x b r (by omega) hb hr
  · intro x b j r hx hb hj hr
    by_cases c : x < g1.bo
    · rcases h1.arg x b j r hx (low x b c hb) hj hr with a | ⟨a0, y, b', hy1, hy2, hy3⟩
      · rcases ha1 r a with a | ⟨a0, y, b', hy1, hy2, hy3⟩
        · exact Or.inl a
        · exact Or.inr ⟨a0, y, b', by omega, hy2, hy3⟩
      · exact Or.inr ⟨a0, y, b', hy1, up y b' hy2, hy3⟩
    · rcases h2.arg x b j r (by omega) hb hj hr with a | ⟨a0, y, b', hy1, hy2, hy3⟩
      · exact Or.inl (ha2 r a)
      · exact Or.inr ⟨a0, y, b', by omega, hy2, hy3⟩
  · intro x b j b2 hx hb hj hb2
    by_cases c : x < g1.bo
    · have hbx := low x b c hb
      have hlt := (h1.jmp x b j hx hbx hj).1
      exact h1.arity x b j b2 hx hbx hj (low j.there b2 (by omega) hb2)
    · exact h2.arity x b j b2 (by omega) hb hj hb2
  · intro x b j hx hb ht hj
    by_cases c : x < g1.bo
    · exact h1.two x b j hx (low x b c hb) ht hj
    · exact h2.two x b j (by omega) hb ht hj
  · intro x b hx hb r hr
    by_cases c : x < g1.bo
    · have h3 := h1.regs x b hx (low x b c hb) r hr
      have h4 := h2.re
      omega
    · exact h2.regs x b (by omega) hb r hr
  · intro x b j hx hb hj
    by_cases c : x < g1.bo
    · exact h1.nn x b j hx (low x b c hb) hj
    · exact h2.nn x b j (by omega) hb hj

/-- **`+emit` of one block.** -/
theorem reg_emit {B lo0 : Nat} {g g' : Comp.Gen TM} {b : Blob} {x : Nat} (lo : Nat → Nat)
    {T : Nat → Prop} {Src : Nat → Nat → Prop} {ASrc Dfs : Nat → Prop}
    (hrun : (emit b : CM TM Nat) g = some (x, g')) (hd : g.drop = false) (hl : Lab g)
    (hj : ∀ j ∈ getJmps b.fin, j.there < g.bo ∧ T j.there)
    (hlo : lo0 ≤ lo g.bo)
    (hrd : ∀ i r, ReadAt b i r → r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ Src g.bo r)
    (hdf : ∀ r ∈ blockDefs b, Dfs r) (hnd : (blockDefs b).Nodup) (hpar : ∀ r ∈ b.par, B ≤ r)
    (harg : ∀ j ∈ getJmps b.fin, ∀ r, some r ∈ j.args → ASrc r ∨ (B ≤ r ∧ r ∈ b.body.filterMap aliasDst))
    (har : ∀ j ∈ getJmps b.fin, ∀ b2, HoonMap.get g.blocks j.there = some b2 → j.args.length = b2.par.length)
    (htwo : twoWay b.fin = true → ∀ j ∈ getJmps b.fin, j.args = [])
    (hregs : ∀ r ∈ b.par ++ (b.body.flatMap poleRegs ++ finRegs b.fin), r < g.re)
    (hnn : ∀ j ∈ getJmps b.fin, Option.none ∉ j.args) :
    x = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.cond = g.cond ∧ g'.drop = g.drop ∧
      HoonMap.get g'.blocks g.bo = some b ∧ Reg B lo0 g g' lo T Src ASrc Dfs := by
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
  refine ⟨rfl, rfl, rfl, rfl, rfl, by rw [hget, if_pos rfl],
    ⟨?_, Nat.le_succ _, Nat.le_refl _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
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
  · intro k b' j hk hb' hj'
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact ⟨(hj j hj').1, (hj j hj').2, fun y hy _ h2 => absurd h2 (Nat.not_lt.mpr hy)⟩
  · intro y hy hy'
    have hy2 : y < g.bo + 1 := hy'
    have e : y = g.bo := by omega
    rw [e]; exact hlo
  · intro k b' i r hk hb' hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    rcases hrd i r hr with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
  · intro k b' r hk hb' hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact hdf r hr
  · intro k b' hk hb'
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact hnd
  · intro k b1 k' b2 r hk hk' hb1 hb2 _ _
    obtain ⟨rfl, _⟩ := new k b1 hk hb1
    obtain ⟨rfl, _⟩ := new k' b2 hk' hb2
    rfl
  · intro k b' r hk hb' hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact hpar r hr
  · intro k b' j r hk hb' hj' hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    rcases harg j hj' r hr with a | ⟨a0, a⟩
    · exact Or.inl a
    · exact Or.inr ⟨a0, g.bo, b', Nat.le_refl _, hb', a⟩
  · intro k b' j b2 hk hb' hj' hb2
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    have hb2' : HoonMap.get (HoonMap.put g.blocks g.bo b') j.there = some b2 := hb2
    rw [hget, if_neg (Nat.ne_of_lt (hj j hj').1)] at hb2'
    exact har j hj' b2 hb2'
  · intro k b' j hk hb' ht hj'
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact htwo ht j hj'
  · intro k b' hk hb' r hr
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact hregs r hr
  · intro k b' j hk hb' hj'
    obtain ⟨rfl, rfl⟩ := new k b' hk hb'
    exact hnn j hj'

/-- **The registers of an emitted block**: parameters at or above `B`, registers defined (`Dfs`) or read from
outside (`Src`); so below `N0` or at or above `lo'` when those are. -/
theorem Reg.newRegs {B lo0 N0 lo' : Nat} {g g' : Comp.Gen TM} {lo : Nat → Nat} {T : Nat → Prop}
    {Src : Nat → Nat → Prop} {ASrc Dfs : Nat → Prop} (R : Reg B lo0 g g' lo T Src ASrc Dfs)
    (hB : lo' ≤ B) (hS : ∀ x r, Src x r → r < N0 ∨ lo' ≤ r) (hD : ∀ r, Dfs r → r < N0 ∨ lo' ≤ r)
    {x : Nat} {b : Blob} (hx : g.bo ≤ x) (hb : HoonMap.get g'.blocks x = some b) :
    (∀ p ∈ b.body, ∀ r ∈ poleRegs p, r < N0 ∨ lo' ≤ r) ∧ ∀ r ∈ finRegs b.fin, r < N0 ∨ lo' ≤ r := by
  have hdef : ∀ r ∈ blockDefs b, r < N0 ∨ lo' ≤ r := fun r hr => hD r (R.defs x b r hx hb hr)
  have hrd : ∀ i r, ReadAt b i r → r < N0 ∨ lo' ≤ r := by
    intro i r hr
    rcases R.read x b i r hx hb hr with c | c | c | ⟨y, b', hxy, _, hb', c⟩
    · exact Or.inr (Nat.le_trans hB (R.par x b r hx hb c))
    · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
      exact hdef r (List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_mem_take hop, hd⟩))
    · exact hS x r c
    · exact hD r (R.defs y b' r (by omega) hb' c)
  refine ⟨fun p hp r hr => ?_, fun r hr => hrd b.body.length r (Or.inr ⟨rfl, hr⟩)⟩
  by_cases c : aliasDst p = some r
  · exact hdef r (List.mem_append_right _ (List.mem_filterMap.2 ⟨p, hp, c⟩))
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    refine hrd i r (Or.inl ?_)
    rw [List.head?_drop, hi]
    show r ∈ aliasReads p
    unfold aliasReads
    cases hd : aliasDst p with
    | none => exact hr
    | some d =>
      refine (List.mem_erase_of_ne ?_).2 hr
      intro e
      exact c (by rw [hd, e])

#print axioms Reg.app
#print axioms Reg.newRegs
#print axioms reg_emit

end Formalization.SkaModel.Total
