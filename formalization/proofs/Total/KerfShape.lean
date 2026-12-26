import proofs.Total.KerfOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What `+kerf` leaves in the state

`+kerf` emits one block, takes one register `r` for the subject, and walks the need (`+walk-lazy` with
the gate of `+kern`): at the block of each part of the need it puts ops in front of the body, and for a block that
is not its own it reads `r` through a new proxy register recorded in `cond`.

`kerf_sh` says what the state is after it, as far as (OPT-INV) needs: `WSh`.  Every block is an old block with a
prefix `P k` in front of its body (the empty prefix where the walk did nothing); `cond` is the old `cond` and new
entries, each a proxy of `r`; the destinations of `P k` are the registers of the parts of the need at `k` and new
registers (`List.Perm`), a new register is in one prefix and is no proxy; each op of `P k` reads `r`, a proxy of
`r`, or a destination of an earlier op of `P k`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Lazy

/-- A block with ops put in front of its body (`+add-ops`). -/
def addB (p : List Pole) (b : Blob) : Blob := { b with body := p ++ b.body }

theorem addB_addB (p q : List Pole) (b : Blob) : addB p (addB q b) = addB (p ++ q) b := by
  simp [addB, List.append_assoc]

theorem map_addB_nil (x : Option Blob) : x.map (addB []) = x := by cases x <;> rfl

theorem map_addB_addB (p q : List Pole) (x : Option Blob) : (x.map (addB q)).map (addB p) = x.map (addB (p ++ q)) := by
  cases x <;> simp [addB_addB]

/-- The registers of the entries of a list at block `k` (`entRegs` of `PreOpt.lean` on a list). -/
def entRegsL (es : List (LazyEnt LS)) (k : Nat) : List Nat :=
  (es.filter fun e => e.o == k).flatMap fun e => flattenNeed e.sure.ned

theorem entRegsL_cons (e : LazyEnt LS) (es : List (LazyEnt LS)) (k : Nat) :
    entRegsL (e :: es) k = (if e.o = k then flattenNeed e.sure.ned else []) ++ entRegsL es k := by
  unfold entRegsL
  by_cases h : e.o = k
  · simp [List.filter_cons, h]
  · simp [List.filter_cons, h]

/-! ## The single steps -/

theorem addOps_sh {o : Nat} {ops : List Pole} {g g' : Comp.Gen TM} {u : Unit} (h : addOps o ops g = some (u, g'))
    (hd : g.drop = false) :
    ∃ b, HoonMap.get g.blocks o = some b ∧ g' = { g with blocks := HoonMap.put g.blocks o (addB ops b) } := by
  unfold addOps at h
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)] at h
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp h
  cases eb
  exact ⟨b, hb, rfl⟩

theorem proxy_sh {r o p : Nat} {g g' : Comp.Gen TM} (h : proxy r o g = some (p, g')) (hd : g.drop = false) :
    p = g.re ∧ ∃ tag, g' = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } := by
  unfold proxy at h
  have h' : (if g.drop = true then some (g.re, { g with re := g.re + 1 })
      else (HoonMap.get g.tags o).map fun tag =>
        (g.re, { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) })) = some (p, g') := h
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)] at h'
  obtain ⟨tag, -, et⟩ := Option.map_eq_some_iff.mp h'
  cases et
  exact ⟨rfl, tag, rfl⟩

theorem emit_sh {b : Blob} {o : Nat} {g g' : Comp.Gen TM} (h : emit b g = some (o, g')) (hd : g.drop = false) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := h
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)] at e'
  cases e'
  exact ⟨rfl, rfl⟩

/-! ## The gate of `+kern` -/

/-- **What one call of the gate of `+kern` does** at the block `l`, from `g` to `g'`: the prefix `pre` in front of
the block, read from `src`, which is `r` or a new proxy of `r`; the new registers `F`. -/
structure GateSh (r l : Nat) (sur : Sure LS) (g g' : Comp.Gen TM) (pre : List Pole) (src : Nat) (F : List Nat) :
    Prop where
  blocks : ∀ k, HoonMap.get g'.blocks k = if k = l then (HoonMap.get g.blocks k).map (addB pre) else HoonMap.get g.blocks k
  cond : (src = r ∧ g'.cond = g.cond) ∨ (g.re ≤ src ∧ src < g'.re ∧
    ∃ tag, ∀ k, HoonMap.get g'.cond k = if k = src then some (r, tag) else HoonMap.get g.cond k)
  perm : (dsts pre).Perm (flattenNeed sur.ned ++ F)
  nd : F.Nodup
  fresh : ∀ x ∈ F, g.re ≤ x ∧ x < g'.re ∧ x ≠ src
  rd : RdP (· = src) pre
  re : g.re ≤ g'.re
  drop : g'.drop = g.drop

theorem kernGate_sh {r o l : Nat} {sur : Sure LS} {g g' : Comp.Gen TM} {u : Unit}
    (h : kernGate r o l sur g = some (u, g')) (hd : g.drop = false) (hr : r < g.re) :
    ∃ pre src F, GateSh r l sur g g' pre src F := by
  unfold kernGate at h
  obtain ⟨⟨ned, lop⟩, g1, e1, h⟩ := bindC_some h
  obtain ⟨hg1, hre1, FL, pmL, ndL, frL, rdL, noL⟩ := sureRequireLook_sh sur g g1 ned lop e1
  have b1 : g1.blocks = g.blocks := by rw [hg1]
  have c1 : g1.cond = g.cond := by rw [hg1]
  have d1 : g1.drop = g.drop := by rw [hg1]
  have h : (if ned = Need.none then (pure () : CM TM Unit) else do
      addOps l lop
      let src ← (if l = o then pure r else proxy r l : CM TM Nat)
      let ops ← kernNeed src ned
      addOps l ops) g1 = some (u, g') := h
  by_cases hn : ned = Need.none
  · rw [ite_eq_left hn] at h
    cases h
    obtain ⟨rfl, hs⟩ := noL hn
    refine ⟨[], r, [], ⟨fun k => ?_, Or.inl ⟨rfl, c1⟩, ?_, List.nodup_nil, fun x hx => (nomatch hx), trivial,
      hre1, d1⟩⟩
    · rw [b1, map_addB_nil]; split <;> rfl
    · rw [hs]; exact List.Perm.refl _
  · rw [ite_eq_right hn] at h
    obtain ⟨u2, g2, e2, hB⟩ := bindC_some h
    obtain ⟨b, hb, hg2⟩ := addOps_sh e2 (d1.trans hd)
    subst hg2
    obtain ⟨src, g3, e3, hC⟩ := bindC_some hB
    obtain ⟨ops, g4, e4, hD⟩ := bindC_some hC
    clear hB hC
    obtain ⟨hg4, hre4, FK, pmK, ndK, frK, rdK⟩ := kernNeed_sh e4
    have b4 : g4.blocks = g3.blocks := by rw [hg4]
    have c4 : g4.cond = g3.cond := by rw [hg4]
    have d4 : g4.drop = g3.drop := by rw [hg4]
    -- the facts that do not depend on the source
    have pm : (dsts (ops ++ lop)).Perm (flattenNeed sur.ned ++ (FL ++ FK)) := by
      rw [dsts_append]
      rw [List.perm_iff_count] at pmL pmK ⊢
      intro a
      have := pmL a
      have := pmK a
      simp only [List.count_append] at *
      omega
    have rd : RdP (· = src) (ops ++ lop) :=
      RdP.append rdK (RdP.mono (fun x hx => Or.inl (pmK.symm.subset (List.mem_append_left _ hx))) rdL)
    by_cases ho : l = o
    · rw [ite_eq_left ho] at e3
      cases e3
      have d3 : g1.drop = false := d1.trans hd
      obtain ⟨b4', hb4, hg'⟩ := addOps_sh hD (d4.trans d3)
      subst hg'
      have hb4'' : b4' = addB lop b := by
        rw [b4] at hb4
        have : HoonMap.get (HoonMap.put g1.blocks l (addB lop b)) l = some b4' := hb4
        rw [HoonMap.get_put, ite_eq_left rfl] at this
        exact (Option.some.inj this).symm
      subst hb4''
      have hre4' : g1.re ≤ g4.re := hre4
      replace frK : ∀ x ∈ FK, g1.re ≤ x ∧ x < g4.re := frK
      have bl : ∀ k, HoonMap.get (HoonMap.put g4.blocks l (addB ops (addB lop b))) k =
          if k = l then (HoonMap.get g.blocks k).map (addB (ops ++ lop)) else HoonMap.get g.blocks k := by
        intro k
        rw [HoonMap.get_put, b4]
        show (if k = l then some (addB ops (addB lop b)) else
          HoonMap.get (HoonMap.put g1.blocks l (addB lop b)) k) = _
        by_cases hk : k = l
        · subst hk
          rw [ite_eq_left rfl, ite_eq_left rfl, ← b1, hb, addB_addB]; rfl
        · rw [ite_eq_right hk, ite_eq_right hk, HoonMap.get_put, ite_eq_right hk, b1]
      have fr : ∀ x ∈ FL ++ FK, g.re ≤ x ∧ x < g4.re ∧ x ≠ r := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := frL x hx
          exact ⟨this.1, by omega, by omega⟩
        · have := frK x hx
          exact ⟨by omega, this.2, by omega⟩
      have re' : g.re ≤ g4.re := by omega
      exact ⟨ops ++ lop, r, FL ++ FK, ⟨bl, Or.inl ⟨rfl, c4.trans c1⟩, pm,
        nodup_ranges (b := g1.re) ndL ndK (fun x hx => (frL x hx).2) (fun y hy => (frK y hy).1), fr, rd, re',
        d4.trans (d3.trans hd.symm)⟩⟩
    · rw [ite_eq_right ho] at e3
      obtain ⟨es, tag, hg3⟩ := proxy_sh e3 (d1.trans hd)
      have es' : src = g1.re := es
      subst es'
      subst hg3
      have d3 : g4.drop = false := d4.trans (d1.trans hd)
      obtain ⟨b4', hb4, hg'⟩ := addOps_sh hD d3
      subst hg'
      have hb4'' : b4' = addB lop b := by
        rw [b4] at hb4
        have : HoonMap.get (HoonMap.put g1.blocks l (addB lop b)) l = some b4' := hb4
        rw [HoonMap.get_put, ite_eq_left rfl] at this
        exact (Option.some.inj this).symm
      subst hb4''
      have hre4' : g1.re + 1 ≤ g4.re := hre4
      replace frK : ∀ x ∈ FK, g1.re + 1 ≤ x ∧ x < g4.re := frK
      have bl : ∀ k, HoonMap.get (HoonMap.put g4.blocks l (addB ops (addB lop b))) k =
          if k = l then (HoonMap.get g.blocks k).map (addB (ops ++ lop)) else HoonMap.get g.blocks k := by
        intro k
        rw [HoonMap.get_put, b4]
        show (if k = l then some (addB ops (addB lop b)) else
          HoonMap.get (HoonMap.put g1.blocks l (addB lop b)) k) = _
        by_cases hk : k = l
        · subst hk
          rw [ite_eq_left rfl, ite_eq_left rfl, ← b1, hb, addB_addB]; rfl
        · rw [ite_eq_right hk, ite_eq_right hk, HoonMap.get_put, ite_eq_right hk, b1]
      have cd : ∀ k, HoonMap.get g4.cond k = if k = g1.re then some (r, tag) else HoonMap.get g.cond k := by
        intro k
        rw [c4]
        show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = _
        rw [HoonMap.get_put, c1]
      have fr : ∀ x ∈ FL ++ FK, g.re ≤ x ∧ x < g4.re ∧ x ≠ g1.re := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := frL x hx
          exact ⟨this.1, by omega, by omega⟩
        · have := frK x hx
          exact ⟨by omega, this.2, by omega⟩
      have re' : g.re ≤ g4.re := by omega
      have lt' : g1.re < g4.re := by omega
      exact ⟨ops ++ lop, g1.re, FL ++ FK, ⟨bl, Or.inr ⟨hre1, lt', tag, cd⟩, pm,
        nodup_ranges (b := g1.re) ndL ndK (fun x hx => (frL x hx).2) (fun y hy => (by have := (frK y hy).1; omega)),
        fr, rd, re', d3.trans hd.symm⟩⟩

/-! ## The walk -/

/-- **The state of the walk of `+kern`** from `g0` (the state behind the `+re` of the register `r`) to `g`: the
prefixes `P`, the registers of the need met so far at each block `RA`, the new registers `FA`. -/
structure WSh (r : Nat) (g0 g : Comp.Gen TM) (P : Nat → List Pole) (RA FA : Nat → List Nat) : Prop where
  blocks : ∀ k, HoonMap.get g.blocks k = (HoonMap.get g0.blocks k).map (addB (P k))
  re : g0.re ≤ g.re
  drop : g.drop = g0.drop
  condOld : ∀ k e, HoonMap.get g0.cond k = some e → HoonMap.get g.cond k = some e
  condNew : ∀ k e, HoonMap.get g.cond k = some e → HoonMap.get g0.cond k = some e ∨ (g0.re ≤ k ∧ e.1 = r)
  condLt : ∀ k e, HoonMap.get g.cond k = some e → k < g.re
  perm : ∀ k, (dsts (P k)).Perm (RA k ++ FA k)
  fresh : ∀ k x, x ∈ FA k → g0.re ≤ x ∧ x < g.re ∧ HoonMap.get g.cond x = none
  uniq : ∀ k k' x, x ∈ FA k → x ∈ FA k' → k = k'
  fnd : ∀ k, (FA k).Nodup
  rd : ∀ k, RdP (fun x => x = r ∨ ∃ t, HoonMap.get g.cond x = some (r, t)) (P k)

theorem WSh.init {r : Nat} {g0 : Comp.Gen TM} (hc : ∀ k e, HoonMap.get g0.cond k = some e → k < g0.re) :
    WSh r g0 g0 (fun _ => []) (fun _ => []) (fun _ => []) :=
  ⟨fun k => (map_addB_nil _).symm, Nat.le_refl _, rfl, fun _ _ h => h, fun _ _ h => Or.inl h, hc,
    fun _ => List.Perm.refl _, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => List.nodup_nil,
    fun _ => trivial⟩

theorem WSh.congr {r : Nat} {g0 g : Comp.Gen TM} {P : Nat → List Pole} {RA RA' FA : Nat → List Nat}
    (h : WSh r g0 g P RA FA) (e : ∀ k, RA' k = RA k) : WSh r g0 g P RA' FA := by
  have : RA' = RA := funext e
  rw [this]; exact h

/-- One gate more. -/
theorem WSh.step {r l : Nat} {sur : Sure LS} {g0 g g' : Comp.Gen TM} {P : Nat → List Pole} {RA FA : Nat → List Nat}
    {pre : List Pole} {src : Nat} {F : List Nat} (h : WSh r g0 g P RA FA) (hG : GateSh r l sur g g' pre src F) :
    WSh r g0 g' (fun k => if k = l then pre ++ P l else P k)
      (fun k => if k = l then RA l ++ flattenNeed sur.ned else RA k) (fun k => if k = l then FA l ++ F else FA k) := by
  -- the old entries of `cond` stay, the new one is a proxy of `r`
  have cOld : ∀ k e, HoonMap.get g.cond k = some e → HoonMap.get g'.cond k = some e := by
    intro k e hk
    rcases hG.cond with ⟨-, ec⟩ | ⟨hle, -, tag, ht⟩
    · rw [ec]; exact hk
    · rw [ht, ite_eq_right]
      · exact hk
      · have := h.condLt k e hk; omega
  have cNew : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨ (k = src ∧ g.re ≤ k ∧ e.1 = r) := by
    intro k e hk
    rcases hG.cond with ⟨-, ec⟩ | ⟨hle, -, tag, ht⟩
    · rw [ec] at hk; exact Or.inl hk
    · rw [ht] at hk
      by_cases e1 : k = src
      · rw [ite_eq_left e1] at hk
        cases hk
        exact Or.inr ⟨e1, by omega, rfl⟩
      · rw [ite_eq_right e1] at hk; exact Or.inl hk
  have cNone : ∀ x, g.re ≤ x → x ≠ src → HoonMap.get g'.cond x = none := by
    intro x hx hne
    have hn : HoonMap.get g.cond x = none := by
      cases hc : HoonMap.get g.cond x with
      | none => rfl
      | some e => have := h.condLt x e hc; omega
    rcases hG.cond with ⟨-, ec⟩ | ⟨hle, -, tag, ht⟩
    · rw [ec]; exact hn
    · rw [ht, ite_eq_right hne]; exact hn
  have cKeep : ∀ x, x < g.re → HoonMap.get g.cond x = none → HoonMap.get g'.cond x = none := by
    intro x hx hn
    rcases hG.cond with ⟨-, ec⟩ | ⟨hle, -, tag, ht⟩
    · rw [ec]; exact hn
    · rw [ht, ite_eq_right (by omega)]; exact hn
  have hre := hG.re
  refine ⟨fun k => ?_, by have := h.re; omega, hG.drop.trans h.drop, fun k e hk => cOld k e (h.condOld k e hk),
    fun k e hk => ?_, fun k e hk => ?_, fun k => ?_, fun k x hx => ?_, fun k k' x hx hx' => ?_, fun k => ?_,
    fun k => ?_⟩
  · rw [hG.blocks]
    by_cases hk : k = l
    · subst hk
      simp only [ite_true]
      rw [h.blocks, map_addB_addB]
    · simp only [hk, ite_false]
      exact h.blocks k
  · rcases cNew k e hk with h1 | ⟨-, h1, h2⟩
    · exact h.condNew k e h1
    · exact Or.inr ⟨by have := h.re; omega, h2⟩
  · rcases cNew k e hk with h1 | ⟨h1, -, -⟩
    · have := h.condLt k e h1; omega
    · rcases hG.cond with ⟨e2, -⟩ | ⟨-, h3, -⟩
      · -- the source is `r`: then `k` is an old key
        rcases hG.cond with ⟨-, ec⟩ | ⟨h4, h5, -⟩
        · rw [ec] at hk
          have := h.condLt k e hk; omega
        · omega
      · omega
  · by_cases hk : k = l
    · subst hk
      simp only [ite_true]
      rw [dsts_append]
      have p1 := hG.perm
      have p2 := h.perm k
      rw [List.perm_iff_count] at p1 p2 ⊢
      intro a
      have := p1 a
      have := p2 a
      simp only [List.count_append] at *
      omega
    · simp only [hk, ite_false]
      exact h.perm k
  · have old : ∀ k, x ∈ FA k → g0.re ≤ x ∧ x < g'.re ∧ HoonMap.get g'.cond x = none := fun k hx => by
      have := h.fresh k x hx
      exact ⟨this.1, by omega, cKeep x this.2.1 this.2.2⟩
    by_cases hk : k = l
    · subst hk
      simp only [ite_true] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact old k hx
      · have := hG.fresh x hx
        exact ⟨by have := h.re; omega, this.2.1, cNone x this.1 this.2.2⟩
    · simp only [hk, ite_false] at hx
      exact old k hx
  · have mix : ∀ k, x ∈ FA k → x ∈ F → False := fun k h1 h2 => by
      have := (h.fresh k x h1).2.1
      have := (hG.fresh x h2).1
      omega
    by_cases hk : k = l <;> by_cases hk' : k' = l
    · rw [hk, hk']
    · subst hk
      simp only [ite_true] at hx
      simp only [hk', ite_false] at hx'
      rcases List.mem_append.1 hx with hx | hx
      · exact h.uniq _ _ x hx hx'
      · exact (mix _ hx' hx).elim
    · subst hk'
      simp only [hk, ite_false] at hx
      simp only [ite_true] at hx'
      rcases List.mem_append.1 hx' with hx' | hx'
      · exact h.uniq _ _ x hx hx'
      · exact (mix _ hx hx').elim
    · simp only [hk, ite_false] at hx
      simp only [hk', ite_false] at hx'
      exact h.uniq _ _ x hx hx'
  · by_cases hk : k = l
    · subst hk
      simp only [ite_true]
      exact nodup_ranges (b := g.re) (h.fnd k) hG.nd (fun x hx => (h.fresh k x hx).2.1) (fun y hy => (hG.fresh y hy).1)
    · simp only [hk, ite_false]
      exact h.fnd k
  · have up : ∀ x, (x = r ∨ ∃ t, HoonMap.get g.cond x = some (r, t)) →
        (x = r ∨ ∃ t, HoonMap.get g'.cond x = some (r, t)) := fun x hx =>
      hx.imp id fun ⟨t, ht⟩ => ⟨t, cOld x _ ht⟩
    by_cases hk : k = l
    · subst hk
      simp only [ite_true]
      refine RdP.append (RdP.mono (fun x hx => ?_) hG.rd) (RdP.mono (fun x hx => Or.inr (up x hx)) (h.rd k))
      have hx' : x = src := hx
      subst hx'
      rcases hG.cond with ⟨e2, -⟩ | ⟨-, -, tag, ht⟩
      · exact Or.inl e2
      · exact Or.inr ⟨tag, by rw [ht, ite_eq_left rfl]⟩
    · simp only [hk, ite_false]
      exact RdP.mono up (h.rd k)

theorem walkEnts_sh {r o : Nat} {g0 : Comp.Gen TM} (hd0 : g0.drop = false) (hr : r < g0.re) :
    ∀ (es : List (LazyEnt LS)) (g g' : Comp.Gen TM) (u : Unit) (P : Nat → List Pole) (RA FA : Nat → List Nat),
      WSh r g0 g P RA FA → walkEnts (kernGate r o) es g = some (u, g') →
      ∃ P' FA', WSh r g0 g' P' (fun k => RA k ++ entRegsL es k) FA'
  | [], g, g', u, P, RA, FA, hW, h => by
    cases h
    exact ⟨P, FA, hW.congr fun k => by simp [entRegsL]⟩
  | e :: rest, g, g', u, P, RA, FA, hW, h => by
    simp only [walkEnts] at h
    obtain ⟨u1, g1, e1, h⟩ := bindC_some h
    obtain ⟨pre, src, F, hG⟩ := kernGate_sh e1 (hW.drop.trans hd0) (by have := hW.re; omega)
    obtain ⟨P', FA', hW'⟩ := walkEnts_sh hd0 hr rest g1 g' u _ _ _ (hW.step hG) h
    refine ⟨P', FA', hW'.congr fun k => ?_⟩
    rw [entRegsL_cons]
    by_cases hk : k = e.o
    · subst hk; simp
    · have hk' : ¬ e.o = k := fun h => hk h.symm
      simp [hk, hk']

/-- **What `+kern` leaves.** -/
theorem kern_sh {o r : Nat} {laz : Lazy LS} {g g' : Comp.Gen TM} (h : kern o laz g = some (r, g'))
    (hd : g.drop = false) (hc : ∀ k e, HoonMap.get g.cond k = some e → k < g.re) :
    r = g.re ∧ ∃ P FA, WSh g.re { g with re := g.re + 1 } g' P
      (fun k => (if k = o then flattenNeed laz.sure.ned else []) ++ entRegsL laz.ents k) FA := by
  unfold kern at h
  obtain ⟨r0, g1, e1, h⟩ := bindC_some h
  cases e1
  obtain ⟨gg, g2, e2, h⟩ := bindC_some h
  cases e2
  have h : (if g.drop = true then (pure g.re : CM TM Nat) else do
      walkLazy (kernGate g.re o) o laz
      pure g.re) { g with re := g.re + 1 } = some (r, g') := h
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)] at h
  obtain ⟨u, g3, e3, h⟩ := bindC_some h
  cases h
  unfold walkLazy at e3
  obtain ⟨u1, g4, e4, h⟩ := bindC_some e3
  have hW0 : WSh g.re { g with re := g.re + 1 } { g with re := g.re + 1 } (fun _ => []) (fun _ => []) (fun _ => []) :=
    WSh.init fun k e hk => Nat.lt_succ_of_lt (hc k e hk)
  obtain ⟨pre, src, F, hG⟩ := kernGate_sh e4 hd (Nat.lt_succ_self _)
  obtain ⟨P', FA', hW'⟩ := walkEnts_sh (g0 := { g with re := g.re + 1 }) hd (Nat.lt_succ_self _) laz.ents g4 g' u
    _ _ _ (hW0.step hG) h
  refine ⟨rfl, P', FA', hW'.congr fun k => ?_⟩
  by_cases hk : k = o <;> simp [hk]

/-- **What `+kerf` leaves**: it returns its block, at the old `bo-gen`, and the register of the subject, the old
`re-gen`; behind it the state is the state with that block (an empty body and the hop to `then.nex`) and the walk
of `+kern` over the need. -/
theorem kerf_sh {nex : NextL LS} {g g' : Comp.Gen TM} {p : Nat × Nat} (h : kerf nex g = some (p, g'))
    (hd : g.drop = false) (hc : ∀ k e, HoonMap.get g.cond k = some e → k < g.re) :
    p = (g.bo, g.re) ∧ ∃ P FA,
      WSh g.re { g with re := g.re + 1, bo := g.bo + 1,
                        blocks := HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop nex.th⟩ } g' P
        (fun k => (if k = g.bo then flattenNeed nex.laz.sure.ned else []) ++ entRegsL nex.laz.ents k) FA := by
  unfold kerf at h
  obtain ⟨o, g1, e1, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := emit_sh e1 hd
  obtain ⟨r, g2, e2, h⟩ := bindC_some h
  cases h
  obtain ⟨rfl, P, FA, hW⟩ := kern_sh e2 hd hc
  exact ⟨rfl, P, FA, hW⟩

end Formalization.SkaModel.Total
