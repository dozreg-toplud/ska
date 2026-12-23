import lemmas.Fin.FinCoSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (COERCE) at every compile: the walk of `+coerce-lazy` over blocks and soft labels (track RN1, run 40,
Fable 5.2, 2026-12-22)

`+coerce-lazy` (Hoon line 6879) walks the sure part of the need at `then.nex` and every entry of the need.  At an
entry at a block it puts ops in front of the block (the finish track's `coerce_gate`, `Fin/FinGate.lean`); at an
entry at a soft label it records requests at the call of the label and puts moves in front of the block of the
bond (`coerceGate_soft`, `Fin/FinCoSoft.lean`).  The labels are NOT retired, and no proxy is made.

* Section 1, `WkC`: what such a walk leaves, over the requests `L`: ops `K x` in front of each block; at a block
  that is neither a soft label nor the block of a bond they do what the requests of `L` there do (`OpsSem`); at
  the block of a bond they write the nouns `KB x` on a store that meets `P`; the records `R x` at the call are
  read from registers of `Src`; and the cut of the recorded nouns is the cut of the nouns of the requests of
  `L` at the labels of the call, up to `KB x` (`CutRel`).  `WkC.of_wk`, `WkC.of_gate`, `WkC.append`.
* Section 2: the walk over the entries (`walkEntsC`, `walkC`).
* Section 3, `coerceSim_all`: **`CoerceSim` at every compile**, by `RunS_prepK2` and `softX_respKRG`
  (`RunS/RunCoSoft.lean`).

EXECUTED before the proof (rule (1) of the ruling of 2026-12-22): rows `CoRow`, `CoRow2`, `CoRow3` of
`relink/f40/co` on the recorded sets (571 compiles with an entry at a soft label, 636 bonds; with the capes cut
at depths 0..4: 863 compiles, 996 bonds): the cut clause 0 false of 3672 and 5952 runs; the static clauses 0
false, the clause on the registers of a record in the form "of an entry of the call, or new".
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. What the walk of `+coerce-lazy` leaves -/

theorem CutRel.same (cal : List Nat) (x : Option Cut) : CutRel cal [] x x := by
  cases x with
  | none => trivial
  | some c => exact ⟨rfl, fun m y _ => rfl, fun _ _ _ _ q hq => by cases hq⟩

/-- **What the walk of `+coerce-lazy` leaves** over the requests `L`, from `s` to `s'`, on stores that meet `P`
(the registers of `ned-final` hold the parts of the subject); `Src` are the registers of `ned-final`. -/
structure WkC (N : Nat) (P : Regs → Prop) (Src : Nat → Prop) (s s' : GenSf TM) (L : List Req)
    (K : Nat → List Pole) (KB : Nat → List (Nat × Noun)) (R : Nat → List Rec) : Prop where
  prep : Prep K s.g { s'.g with cond := s.g.cond }
  cond : ∀ k, HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  sofp : s'.sofp = s.sofp
  soft : ∀ o, HoonMap.get s'.soft o = (HoonMap.get s.soft o).map fun e => { e with req := R o ++ e.req }
  /-- at a block that is no block of a bond and no soft label: the ops do what the requests there do -/
  sem : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s.sofp x = none →
    OpsSem N P ((K x).map (renPole (unproxy s.g.cond))) (L.filter (·.o == x))
  /-- at the block of a bond: the ops write the nouns `KB o` -/
  ksem : ∀ o e, HoonMap.get s.soft o = some e → ∀ m, P m →
    lopS ((K o).map (renPole (unproxy s.g.cond))) m = some (wr (KB o) m)
  kp : ∀ o m, P m → P (wr (KB o) m)
  rsrc : ∀ o, ∀ z ∈ R o, Src z.1
  rp : ∀ o, ∀ z ∈ R o, ∀ y ∈ flattenNeed z.2.1, ∀ m v, P m → P (HoonMap.put m y (some v))
  /-- the cut of the recorded nouns is the cut of the nouns of the requests at the labels of the call, up to
  the nouns that the ops in front of the block of the bond write -/
  cut : ∀ o e, HoonMap.get s.soft o = some e → ∃ G, pend s L o = some G ∧
    (∀ q ∈ KB o, TReg G q.1 ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re)) ∧
    ∀ (u : Nat → Nat) (m : Regs), (∀ r, Src r → u r = r) → P m →
      ∃ AR, (R o).reverse.mapM (takeRec u m) = some AR ∧
        (∀ x, TReg AR x → TReg G x ∨ (s.g.re ≤ x ∧ x < s'.g.re)) ∧
        CutRel (List.range N) (KB o) (cutAll e.sur e.b.less G) (cutAll e.sur e.b.less AR)

namespace WkC

variable {N : Nat} {P : Regs → Prop} {Src : Nat → Prop} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
  {KB : Nat → List (Nat × Noun)} {R : Nat → List Rec}

theorem re_le (w : WkC N P Src s s' L K KB R) : s.g.re ≤ s'.g.re := w.prep.re_le

theorem drop (w : WkC N P Src s s' L K KB R) : s'.g.drop = s.g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this

theorem unp (w : WkC N P Src s s' L K KB R) : unproxy s'.g.cond = unproxy s.g.cond :=
  funext fun y => unproxy_congr (w.cond y)

/-- The open code of the state that the walk leaves. -/
theorem unpM (w : WkC N P Src s s' L K KB R) (o : Nat) :
    HoonMap.get (unpM s'.g) o = (HoonMap.get (unpM s.g) o).map fun b =>
      ⟨b.par, (K o).map (renPole (unproxy s.g.cond)) ++ b.body, b.fin⟩ := by
  rw [get_unpM, get_unpM, w.unp]
  have hb : HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ := w.prep.blocks o
  rw [hb]
  cases HoonMap.get s.g.blocks o with
  | none => rfl
  | some b => simp [renBlob]

end WkC

/-- The walk over no request. -/
theorem WkC.zero (N : Nat) (P : Regs → Prop) (Src : Nat → Prop) (s : GenSf TM) :
    WkC N P Src s s [] (fun _ => []) (fun _ => []) (fun _ => []) := by
  refine ⟨Prep.refl s.g, fun _ => rfl, rfl, fun o => ?_, fun _ _ _ => OpsSem.nil N P, fun _ _ _ _ _ => rfl,
    fun _ _ h => h, fun _ z hz => (by cases hz), fun _ z hz => (by cases hz), fun o e _ => ?_⟩
  · cases HoonMap.get s.soft o <;> rfl
  · exact ⟨[], rfl, fun q hq => (by cases hq), fun u m _ _ =>
      ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩⟩

/-- **The walk at an entry at a block** (no soft label, no block of a bond), from the finish track's `Wk` with
no new proxy: no record, no op in front of the block of a bond. -/
theorem WkC.of_wk {N : Nat} {P : Regs → Prop} {Src : Nat → Prop} {s : GenSf TM} {g' : Gen TM} {q : Req}
    {K : Nat → List Pole} (w : Wk N P (fun _ => False) s.g g' [q] K)
    (hck : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re)
    (hp : HoonMap.get s.sofp q.o = none) (hs : HoonMap.get s.soft q.o = none) :
    WkC N P Src s ⟨g', s.soft, s.sofp⟩ [q] K (fun _ => []) (fun _ => []) := by
  have hcond : ∀ k, HoonMap.get g'.cond k = HoonMap.get s.g.cond k := by
    intro k
    cases hk : HoonMap.get g'.cond k with
    | none =>
      by_cases hlt : k < s.g.re
      · rw [← w.cond_old k hlt, hk]
      · cases hk0 : HoonMap.get s.g.cond k with
        | none => rfl
        | some e => exact absurd (hck k e hk0) hlt
    | some e =>
      rcases w.cond_new k e hk with h | ⟨_, _, _, q', _, hF, _⟩
      · exact h.symm
      · exact hF.elim
  have hunp : unproxy g'.cond = unproxy s.g.cond := funext fun y => unproxy_congr (hcond y)
  refine ⟨w.prep, hcond, rfl, fun o => ?_, fun x _ _ => ?_, fun o e he m _ => ?_, fun _ _ h => h,
    fun _ z hz => (by cases hz), fun _ z hz => (by cases hz), fun o e he => ?_⟩
  · show HoonMap.get s.soft o = _
    cases HoonMap.get s.soft o <;> rfl
  · rw [← hunp]
    exact w.sem x
  · have hK : K o = [] := w.nil o (filter_o_nil (fun q' hq' e' => by
      rw [List.mem_singleton] at hq'
      subst hq'
      rw [e', he] at hs; cases hs))
    rw [hK]; rfl
  · have hb : atBond s o q = false := by simp [atBond, hp]
    refine ⟨[], by rw [pend_one, hb]; simp, fun q' hq' => (by cases hq'), fun u m _ _ =>
      ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩⟩

/-- **The walk at an entry at a soft label**, from `GateC` (`coerceGate_soft`): ops in front of the block of
the bond of the call of the label only, records at that call only. -/
theorem WkC.of_gate {N : Nat} {P : Regs → Prop} {Src : Nat → Prop} {s s' : GenSf TM} {l : Nat} {su : Sure LS}
    {subj : Noun} {sp : SoftPart} {c : SoftCall} {K : List Pole} {KB : List (Nat × Noun)} {R : List Rec}
    (hG : GateC (List.range N) c.sur c.b.less P Src ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ sp c
      s s' K KB R (fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)))
    (hp : HoonMap.get s.sofp l = some sp) (hc : HoonMap.get s.soft sp.o = some c) (hnl : noLax su.ned = true)
    (hfix : ∀ r, ((r ∈ flattenNeed su.ned ∨ (s.g.re ≤ r ∧ r < s'.g.re)) ∨ Src r) → HoonMap.get s.g.cond r = none)
    (hPw : ∀ m x w, P m → (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) →
      P (HoonMap.put m x (some w))) :
    WkC N P Src s s' [⟨l, su, subj, whole⟩] (fun y => if y = sp.o then K else [])
      (fun y => if y = sp.o then KB else []) (fun y => if y = sp.o then R else []) := by
  have hcond : s'.g.cond = s.g.cond := by
    have := congrArg Gen.cond hG.prep.rest; exact this
  have hT : takePend s ⟨l, su, subj, whole⟩ = some ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ := by
    simp [takePend, hp, hnl]
  refine ⟨hG.prep.recond s.g.cond, fun k => by rw [hcond], hG.sofp, fun o => ?_, fun x hxs hxp => ?_,
    fun o e he m hm => ?_, fun o m hm => ?_, fun o z hz => ?_, fun o z hz y hy m v hm => ?_, fun o e he => ?_⟩
  · rw [hG.soft o]
    by_cases h : o = sp.o
    · subst h; rw [if_pos rfl, hc]; simp
    · rw [if_neg h]
      cases HoonMap.get s.soft o <;> simp [h]
  · have h1 : x ≠ sp.o := fun e => by rw [e, hc] at hxs; cases hxs
    have h2 : ([⟨l, su, subj, whole⟩] : List Req).filter (·.o == x) = [] := filter_o_nil (fun q hq e => by
      rw [List.mem_singleton] at hq
      subst hq
      have e' : l = x := e
      rw [← e', hp] at hxp; cases hxp)
    rw [h2]
    simp only [if_neg h1, List.map_nil]
    exact @OpsSem.nil _ _ N P
  · by_cases h : o = sp.o
    · simp only [if_pos h]
      have hid : K.map (renPole (unproxy s.g.cond)) = K := by
        have : K.map (renPole (unproxy s.g.cond)) = K.map id := List.map_congr_left (fun p hp' =>
          renPole_id _ p (fun r hr => unproxy_fix (hfix r (hG.kreg p hp' r hr))))
        rw [this, List.map_id]
      rw [hid]
      exact hG.ksem m hm
    · simp only [if_neg h, List.map_nil]; rfl
  · by_cases h : o = sp.o
    · simp only [if_pos h]
      exact wr_keeps (D := fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) hPw KB m hG.kb hm
    · simp only [if_neg h]; exact hm
  · by_cases h : o = sp.o
    · simp only [if_pos h] at hz
      exact (hG.recs z hz).1
    · simp only [if_neg h] at hz; cases hz
  · by_cases h : o = sp.o
    · simp only [if_pos h] at hz
      exact hPw m y v hm ((hG.recs z hz).2 y hy)
    · simp only [if_neg h] at hz; cases hz
  · by_cases h : o = sp.o
    · simp only [if_pos h]
      subst h
      have hec : e = c := by rw [hc] at he; exact (Option.some.inj he).symm
      subst hec
      have hb : atBond s sp.o ⟨l, su, subj, whole⟩ = true := by simp [atBond, hp]
      refine ⟨[⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩], by rw [pend_one, if_pos hb, hT]; rfl,
        fun q hq => ?_, fun u m hu hm => ?_⟩
      · exact (hG.kb q hq).imp (fun h1 => ⟨_, List.mem_singleton.2 rfl, h1⟩) id
      · obtain ⟨AR, h1, h2, h3⟩ := hG.cut u m hu hm
        exact ⟨AR, h1, fun x hx => by
            obtain ⟨t, ht, hx'⟩ := hx
            exact (h2 t ht x hx').imp (fun h1 => ⟨_, List.mem_singleton.2 rfl, h1⟩) id,
          CutRel.one h3⟩
    · have hb : atBond s o ⟨l, su, subj, whole⟩ = false := by
        simp [atBond, hp]; exact fun e' => h e'.symm
      refine ⟨[], by rw [pend_one, hb]; simp, fun q hq => ?_, fun u m _ _ => ?_⟩
      · simp only [if_neg h] at hq; cases hq
      · simp only [if_neg h]
        exact ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩

/-- **Two walks one after the other**, over requests apart in their registers, which are below `re-gen`. -/
theorem WkC.append {N : Nat} {P : Regs → Prop} {Src : Nat → Prop} {s s1 s2 : GenSf TM} {L1 L2 : List Req}
    {K1 K2 : Nat → List Pole} {KB1 KB2 : Nat → List (Nat × Noun)} {R1 R2 : Nat → List Rec}
    (h1 : WkC N P Src s s1 L1 K1 KB1 R1) (h2 : WkC N P Src s1 s2 L2 K2 KB2 R2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hlt1 : ∀ q ∈ L1, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hlt2 : ∀ q ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re) :
    WkC N P Src s s2 (L1 ++ L2) (fun x => K2 x ++ K1 x) (fun x => KB2 x ++ KB1 x) (fun x => R2 x ++ R1 x) := by
  have hre1 := h1.re_le
  have hre2 := h2.re_le
  refine ⟨h1.prep.trans (h2.prep.recond s.g.cond), fun k => (h2.cond k).trans (h1.cond k),
    h2.sofp.trans h1.sofp, fun o => ?_, fun x hxs hxp => ?_, fun o e he m hm => ?_, fun o m hm => ?_,
    fun o z hz => ?_, fun o z hz => ?_, fun o e he => ?_⟩
  · rw [h2.soft, h1.soft]
    cases HoonMap.get s.soft o <;> simp [List.append_assoc]
  · rw [List.filter_append]
    show OpsSem N P ((K2 x ++ K1 x).map _) _
    rw [List.map_append]
    have e2 : OpsSem N P _ _ := h2.sem x (by rw [h1.soft, hxs]; rfl) (by rw [h1.sofp]; exact hxp)
    rw [h1.unp] at e2
    exact @OpsSem.append _ _ N P _ _ _ _ (h1.sem x hxs hxp) e2
      (fun q hq e he => hap q (List.mem_filter.1 hq).1 e (List.mem_filter.1 he).1)
  · have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    have e2 := h2.ksem o _ he1 m hm
    rw [h1.unp] at e2
    show lopS ((K2 o ++ K1 o).map _) m = some (wr (KB2 o ++ KB1 o) m)
    rw [List.map_append, lopS_append, e2]
    simp only [Option.bind_some]
    rw [h1.ksem o e he _ (h2.kp o m hm), wr_append]
  · show P (wr (KB2 o ++ KB1 o) m)
    rw [wr_append]
    exact h1.kp o _ (h2.kp o m hm)
  · rcases List.mem_append.1 hz with hz | hz
    · exact h2.rsrc o z hz
    · exact h1.rsrc o z hz
  · rcases List.mem_append.1 hz with hz | hz
    · exact h2.rp o z hz
    · exact h1.rp o z hz
  · have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    obtain ⟨G1, hG1, hkb1, hc1⟩ := h1.cut o e he
    obtain ⟨G2, hG2, hkb2, hc2⟩ := h2.cut o _ he1
    have hG2' : pend s L2 o = some G2 := by rw [← pend_sofp h1.sofp]; exact hG2
    have hG : pend s (L1 ++ L2) o = some (G1 ++ G2) := by rw [pend_append, hG1, hG2']; rfl
    have hg1 : ∀ x, TReg G1 x → x < s.g.re := fun x hx => by
      obtain ⟨q, hq, hr⟩ := treg_pend hG1 hx; exact hlt1 q hq x hr
    have hg2 : ∀ x, TReg G2 x → x < s.g.re := fun x hx => by
      obtain ⟨q, hq, hr⟩ := treg_pend hG2' hx; exact hlt2 q hq x hr
    refine ⟨G1 ++ G2, hG, fun q hq => ?_, fun u m hu hm => ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · rcases hkb2 q hq with h | h
        · exact Or.inl (treg_append.2 (Or.inr h))
        · exact Or.inr ⟨Nat.le_trans hre1 h.1, h.2⟩
      · rcases hkb1 q hq with h | h
        · exact Or.inl (treg_append.2 (Or.inl h))
        · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 hre2⟩
    · obtain ⟨AR1, hAR1, ha1, cr1⟩ := hc1 u m hu hm
      obtain ⟨AR2, hAR2, ha2, cr2⟩ := hc2 u m hu hm
      refine ⟨AR1 ++ AR2, ?_, fun x hx => ?_, ?_⟩
      · show (R2 o ++ R1 o).reverse.mapM _ = _
        rw [List.reverse_append, mapM_append_opt, hAR1, hAR2]
        rfl
      · rcases treg_append.1 hx with hx | hx
        · rcases ha1 x hx with h | h
          · exact Or.inl (treg_append.2 (Or.inl h))
          · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 hre2⟩
        · rcases ha2 x hx with h | h
          · exact Or.inl (treg_append.2 (Or.inr h))
          · exact Or.inr ⟨Nat.le_trans hre1 h.1, h.2⟩
      · refine CutRel.append (D1 := fun y => TReg G1 y ∨ (s.g.re ≤ y ∧ y < s1.g.re))
          (D2 := fun y => TReg G2 y ∨ (s1.g.re ≤ y ∧ y < s2.g.re)) cr1 cr2 ?_ hkb1 hkb2
          (fun x hx => Or.inl hx) (fun x hx => Or.inl hx) ha1 ha2
        rintro y (hy | hy) (hy' | hy')
        · obtain ⟨q, hq, hr⟩ := treg_pend hG1 hy
          obtain ⟨q', hq', hr'⟩ := treg_pend hG2' hy'
          exact hap q hq q' hq' y hr hr'
        · have := hg1 y hy; omega
        · have := hg2 y hy'; omega
        · omega

/-! ## 2. The walk over the entries -/

/-- **What the walk assumes of an entry**: at a block that is no block of a bond, with (LAXFLAT); or at a soft
label of an open call, with no `%lax` in its need. -/
def EntC (s : GenSf TM) (o : Nat) (su : Sure LS) : Prop :=
  (HoonMap.get s.sofp o = none ∧ HoonMap.get s.soft o = none ∧ laxFlat su.ned = true) ∨
  (∃ sp c, HoonMap.get s.sofp o = some sp ∧ HoonMap.get s.soft sp.o = some c ∧ noLax su.ned = true)

section next

variable {N : Nat} {P : Regs → Prop} {Src : Nat → Prop} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
  {KB : Nat → List (Nat × Noun)} {R : Nat → List Rec}

theorem EntC.next {o : Nat} {su : Sure LS} (h : EntC s o su) (w : WkC N P Src s s' L K KB R) : EntC s' o su := by
  rcases h with ⟨hp, hs, hl⟩ | ⟨sp, c, hp, hc, hl⟩
  · exact Or.inl ⟨by rw [w.sofp]; exact hp, by rw [w.soft, hs]; rfl, hl⟩
  · exact Or.inr ⟨sp, { c with req := R sp.o ++ c.req }, by rw [w.sofp]; exact hp, by rw [w.soft, hc]; rfl, hl⟩

theorem CoJ.nextC {nedF : Need} (h : CoJ N nedF s.g) (w : WkC N P Src s s' L K KB R) : CoJ N nedF s'.g :=
  fun y hy => ⟨(h y hy).1, Nat.lt_of_lt_of_le (h y hy).2.1 w.re_le, by rw [w.cond]; exact (h y hy).2.2⟩

/-- After a walk over the first requests, the state is good for a walk over the rest. -/
theorem WalkPre.nextC {L2 : List Req} (h : WalkPre N s.g (L ++ L2)) (w : WkC N P Src s s' L K KB R) :
    WalkPre N s'.g L2 := by
  refine ⟨by rw [w.drop]; exact h.drop, Nat.le_trans h.re w.re_le, (nodup_regsOf_append h.nodup).2.1,
    fun r hr => h.lt r (mem_regsOf_right hr), ?_, ?_⟩
  · intro k e hk
    rw [w.cond k] at hk
    exact Nat.lt_of_lt_of_le (h.ck k e hk) w.re_le
  · intro r hr
    rw [w.cond r]
    exact h.nc r (mem_regsOf_right hr)

end next

/-- **`+coerce-sure` at one entry**, at a block or at a soft label. -/
theorem wkC_entry {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} {o : Nat} {su : Sure LS}
    {s s' : GenSf TM} (hcn : capeNorm less = true) (hfc : FitsCape less d subj) (hfit : fits nedF subj = true)
    (h : coerceLazyS nedF o su less s = some ((), s'))
    (hJ : CoJ N nedF s.g) (hw : WalkPre N s.g [⟨o, su, subj, whole⟩]) (hE : EntC s o su) :
    ∃ fe K KB R, WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s'
      [⟨o, su, subj, fe⟩] K KB R := by
  have hmem : ∀ x ∈ flattenNeed su.ned, x ∈ regsOf [(⟨o, su, subj, whole⟩ : Req)] := fun x hx =>
    mem_regsOf.2 ⟨_, List.mem_singleton.2 rfl, hx⟩
  rcases hE with ⟨hp, hs, hlf⟩ | ⟨sp, c, hp, hc, hnl⟩
  · obtain ⟨g', hg, rfl⟩ := coerceLazyS_block hp h
    have hg' : coerceGateF nedF less o su s.g = some ((), g') := by
      unfold coerceGateF; rw [if_pos hlf]; exact hg
    obtain ⟨⟨fe, K, _, w⟩, _⟩ := coerce_gate N nedF less d subj hcn hfc o su s.g g' hg' hJ hw
    exact ⟨fe, K, _, _, WkC.of_wk w hw.ck hp hs⟩
  · have hPw : ∀ (m : Regs) (x : Nat) (w : Noun), Holds nedF subj m → x ∉ flattenNeed nedF →
        Holds nedF subj (HoonMap.put m x (some w)) := fun m x w hm hx =>
      Holds.congr nedF subj m _ (fun y hy => by
        rw [HoonMap.get_put, if_neg (fun e => hx (by rw [← e]; exact hy))]) hm
    have hlt : ∀ x ∈ flattenNeed su.ned, x < N := fun x hx => hw.lt x (hmem x hx)
    obtain ⟨K, KB, R, hG⟩ := coerceGate_soft (List.range N) c.sur c.b.less (P := fun a => Holds nedF subj a)
      h hw.drop hp hc hcn hfc hfit (fun m hm => hm) hnl
      (by have := hw.nodup; simpa [regsOf] using this)
      (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hw.re)
      (fun r hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) hw.re)
      (fun x hx => ⟨(hJ x hx).2.1, fun h' => by have := hlt x h'; have := (hJ x hx).1; omega⟩) hPw
    refine ⟨whole, _, _, _, WkC.of_gate hG hp hc hnl (fun r hr => ?_) (fun m x w hm hx => hPw m x w hm ?_)⟩
    · rcases hr with (hr | hr) | hr
      · exact hw.nc r (hmem r hr)
      · cases hk : HoonMap.get s.g.cond r with
        | none => rfl
        | some e => have := hw.ck r e hk; omega
      · exact (hJ r hr).2.2
    · intro hn
      have h1 := (hJ x hn).1
      have h2 := (hJ x hn).2.1
      rcases hx with hx | hx
      · have := hlt x hx; omega
      · omega

/-- **The `roll` of `+coerce-lazy` over the entries.** -/
theorem walkEntsC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} (hcn : capeNorm less = true)
    (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (fun o su => coerceLazyS nedF o su less) es s = some ((), s') → CoJ N nedF s.g →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, subj, whole⟩) → (∀ e ∈ es, EntC s e.o e.sure) →
    ∃ L' K KB R, Reform (fun _ => True) (es.map fun e => ⟨e.o, e.sure, subj, whole⟩) L' ∧
      WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s' L' K KB R
  | [], s, s', h, _, _, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨[], _, _, _, trivial, WkC.zero _ _ _ _⟩
  | e :: rest, s, s', h, hJ, hw, hE => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, subj, whole⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw
    obtain ⟨fe, K1, KB1, R1, w1⟩ := wkC_entry hcn hfc hfit h1 hJ hw'.left (hE e (List.mem_cons_self ..))
    have hw1 : WalkPre N s.g ([(⟨e.o, e.sure, subj, fe⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw'.congr rfl
    obtain ⟨L2, K2, KB2, R2, hR2, w2⟩ := walkEntsC hcn hfc hfit rest s1 s' h2 (hJ.nextC w1) (hw1.nextC w1)
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1)
    have hw2 : WalkPre N s.g ([(⟨e.o, e.sure, subj, fe⟩ : Req)] ++ L2) := hw1.congr (by
      rw [regsOf_append, regsOf_append, hR2.regsOf])
    exact ⟨_, _, _, _,
      Reform.cons (q := ⟨e.o, e.sure, subj, whole⟩) (q' := ⟨e.o, e.sure, subj, fe⟩) ⟨rfl, rfl, rfl, trivial⟩ hR2,
      w1.append w2 hw2.apart
        (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_left (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
        (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_right (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)⟩

/-- **`+coerce-lazy` whole**: the sure part at the block of the `next`, then the entries. -/
theorem walkC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} (hcn : capeNorm less = true)
    (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (h : coerceLazyLS nedF less o laz s = some ((), s')) (hJ : CoJ N nedF s.g)
    (hw : WalkPre N s.g (about subj o laz whole)) (h0 : EntC s o laz.sure)
    (hE : ∀ e ∈ laz.ents, EntC s e.o e.sure) :
    ∃ L' K KB R, Reform (fun _ => True) (about subj o laz whole) L' ∧
      WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s' L' K KB R := by
  unfold coerceLazyLS at h
  obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
  have hw' : WalkPre N s.g ([(⟨o, laz.sure, subj, whole⟩ : Req)] ++
      laz.ents.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw
  obtain ⟨fe, K1, KB1, R1, w1⟩ := wkC_entry hcn hfc hfit h1 hJ hw'.left h0
  have hw1 : WalkPre N s.g ([(⟨o, laz.sure, subj, fe⟩ : Req)] ++
      laz.ents.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw'.congr rfl
  obtain ⟨L2, K2, KB2, R2, hR2, w2⟩ := walkEntsC hcn hfc hfit laz.ents s1 s' h2 (hJ.nextC w1) (hw1.nextC w1)
    (fun e' he' => (hE e' he').next w1)
  have hw2 : WalkPre N s.g ([(⟨o, laz.sure, subj, fe⟩ : Req)] ++ L2) := hw1.congr (by
    rw [regsOf_append, regsOf_append, hR2.regsOf])
  exact ⟨_, _, _, _,
    Reform.cons (q := ⟨o, laz.sure, subj, whole⟩) (q' := ⟨o, laz.sure, subj, fe⟩) ⟨rfl, rfl, rfl, trivial⟩ hR2,
    w1.append w2 hw2.apart
      (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_left (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
      (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_right (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)⟩

/-! ## 3. (COERCE) at every compile -/

/-- The requests at soft labels without their forms, from the requests without their forms. -/
theorem labsU_unform (s : GenSf TM) (L : List Req) :
    labsU s L = (L.map unform).filter (fun x => (HoonMap.get s.sofp x.1).isSome) := by
  unfold labsU labs
  rw [List.filter_map]
  rfl

theorem Reform.map_unform {Φ : Form → Prop} : ∀ {L L' : List Req}, Reform Φ L L' → L'.map unform = L.map unform
  | [], [], _ => rfl
  | q :: L, q' :: L', h => by
    rw [List.map_cons, List.map_cons, Reform.map_unform h.2]
    obtain ⟨⟨h1, h2, h3, _⟩, _⟩ := h
    simp only [unform, h1, h2, h3]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem about_unform (v : Noun) (o : Nat) (l : Lazy LS) (F : Form) :
    (about v o l F).map unform = (about v o l whole).map unform := by
  simp only [about, entries, List.map_cons, List.map_map]
  rfl

/-- The block and the need of each of the reformed requests of a need. -/
theorem Reform.about_mem {Φ : Form → Prop} {v : Noun} {o : Nat} {l : Lazy LS} {L' : List Req}
    (hR : Reform Φ (about v o l RunSpec.whole) L') :
    ∀ q ∈ L', (q.o = o ∧ q.sur = l.sure) ∨ ∃ e ∈ l.ents, q.o = e.o ∧ q.sur = e.sure := by
  intro q hq
  have h : reF RunSpec.whole q ∈ about v o l RunSpec.whole := by
    rw [← about_reF, ← hR.map_reF RunSpec.whole]; exact List.mem_map_of_mem hq
  rw [about_eq] at h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl ⟨congrArg Req.o h, congrArg Req.sur h⟩
  · obtain ⟨e, he, h'⟩ := List.mem_map.1 h
    exact Or.inr ⟨e, he, (congrArg Req.o h').symm, (congrArg Req.sur h').symm⟩

/-- **(COERCE) AT EVERY COMPILE**: `CoerceSim`, whether or not an entry of the need that `+run` hands back is
at a soft label, from the static part of the state behind `+run` (`PreStS`), (PIECE) of the entries at soft
labels (`hpc`: no register of the need of such an entry is in a recorded need of its call), (LAXFLAT) of the
needs of the entries at blocks, and (CAPE-NORM) for the cape of the bell.  The form of the requests is the glued
form of the block entries' forms; a request at a soft label is read without its form. -/
theorem coerceSim_all {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {b : Bell}
    {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) (R : PreStS S.s1 S.nex)
    (hpc : ∀ e ∈ S.nex.laz.ents, ∀ p, HoonMap.get S.s1.sofp e.o = some p → ∀ c,
      HoonMap.get S.s1.soft p.o = some c → ∀ x ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed x.2.1)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true) :
    CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3 := by
  have hP := post_gen0 (gul := gul) env snd code nm hc hen hsr hcl S.nex S.s1 S.run
  obtain ⟨hg2, hre, hnd, hreg, _⟩ := S.alloc
  have hok := hP.ok
  have hno := R.thNoLab
  have hso : HoonMap.get S.s1.soft S.nex.th.there = none := by
    cases h : HoonMap.get S.s1.soft S.nex.th.there with
    | none => rfl
    | some c => exact absurd rfl (R.thFree _ c h).1
  have hcond2 : S.g2.cond = S.s1.g.cond := congrArg (·.cond) hg2
  have hdrop2 : S.g2.drop = S.s1.g.drop := congrArg (·.drop) hg2
  have hu2 : unpM S.g2 = unpM S.s1.g := by rw [hg2]; rfl
  intro σ O st trace subj mF hfit hfill
  have hfit' : FitsCape S.cape S.dat subj := by
    have h := hfit
    rw [S.less] at h
    exact h
  have hfitN : fits S.nedF subj = true := by
    rw [← fillNeed_isSome whole S.nedF subj HoonMap.empty, hfill]; rfl
  have hJ : CoJ S.s1.g.re S.nedF S.g2 := fun y hy =>
    ⟨(hreg y hy).1, (hreg y hy).2, by rw [hcond2]; exact cond_none_of_ge hok (hreg y hy).1⟩
  have hw : WalkPre S.s1.g.re S.g2 (about subj S.nex.th.there S.nex.laz whole) := by
    refine ⟨?_, hre, ?_, ?_, ?_, ?_⟩
    · rw [hdrop2]; exact hok.nodrop
    · rw [regsOf_about]; exact hP.nodup
    · intro r hr; rw [regsOf_about] at hr; exact (hP.regs r hr).2
    · intro k e hk; rw [hcond2] at hk; exact Nat.lt_of_lt_of_le (hok.cond k e hk).1 hre
    · intro r hr; rw [regsOf_about] at hr; rw [hcond2]; exact hP.ncond r hr
  -- the entries
  have hblk : ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none → HoonMap.get S.s1.soft e.o = none := by
    intro e he hp
    cases h : HoonMap.get S.s1.soft e.o with
    | none => rfl
    | some c => exact absurd rfl (R.entFree e he hp _ c h).1
  have hlab : ∀ l sp, HoonMap.get S.s1.sofp l = some sp → HoonMap.get S.s1.soft l = none := by
    intro l sp hp
    cases h : HoonMap.get S.s1.soft l with
    | none => rfl
    | some c =>
      have h1 := hok.soft.key l c h
      rw [(hok.soft.lab l sp hp).2] at h1
      cases h1
  have h0 : EntC ({ S.s1 with g := S.g2 } : GenSf TM) S.nex.th.there S.nex.laz.sure := Or.inl ⟨hno, hso, hl0⟩
  have hEs : ∀ e ∈ S.nex.laz.ents, EntC ({ S.s1 with g := S.g2 } : GenSf TM) e.o e.sure := by
    intro e he
    cases hp : HoonMap.get S.s1.sofp e.o with
    | none => exact Or.inl ⟨hp, hblk e he hp, hle e he⟩
    | some sp =>
      have h1 := hok.sofp e.o sp hp
      cases hc' : HoonMap.get S.s1.soft sp.o with
      | none => rw [hc'] at h1; cases h1
      | some c => exact Or.inr ⟨sp, c, hp, hc', R.entNoLax e he sp hp⟩
  obtain ⟨Lw, K0, KB, RR, hRf, hwk⟩ := walkC (N := S.s1.g.re) hcn hfit' hfitN S.coerce hJ hw h0 hEs
  -- the ops in the open code
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy S.g2.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM S.s3.g) x =
      (HoonMap.get (unpM S.s1.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef, ← hu2]; exact hwk.unpM x
  have hcond3 : ∀ k, HoonMap.get S.s3.g.cond k = HoonMap.get S.s1.g.cond k := by
    intro k
    have h3 : HoonMap.get S.s3.g.cond k = HoonMap.get S.g2.cond k := hwk.cond k
    rw [hcond2] at h3; exact h3
  have hsoft3 : ∀ x, HoonMap.get S.s3.soft x =
      (HoonMap.get S.s1.soft x).map fun e => { e with req := RR x ++ e.req } := fun x => hwk.soft x
  have hStable : Stable S.s1.g.re (fun a : Regs => Holds S.nedF subj a) := by
    intro a a' ha hab
    exact Holds.congr S.nedF subj a a' (fun x hx => hab x (hreg x hx).1) ha
  have hfr : (World.enter O st trace).frames = [] := rfl
  have hAg : Agree S.s1.g.re HoonMap.empty mF := fun x hx =>
    fillNeed_get whole S.nedF subj HoonMap.empty mF hfill x (fun hx' => by have := (hreg x hx').1; omega)
  have hHolds : Holds S.nedF subj mF := holds_fill whole S.nedF subj HoonMap.empty mF hfill hnd
  -- the requests
  have hLm := hRf.about_mem
  have hLreg : ∀ q ∈ Lw, ∀ r ∈ flattenNeed q.sur.ned, r ∈ lazyRegs S.nex.laz := by
    intro q hq r hr
    rw [← regsOf_about subj S.nex.th.there S.nex.laz whole, ← hRf.regsOf]
    exact mem_regsOf.2 ⟨q, hq, hr⟩
  have hQs : ∀ q ∈ Lw, HoonMap.get S.s1.soft q.o = none := by
    intro q hq
    rcases hLm q hq with ⟨h, _⟩ | ⟨e, he, h, _⟩
    · rw [h]; exact hso
    · rw [h]
      cases hp : HoonMap.get S.s1.sofp e.o with
      | none => exact hblk e he hp
      | some sp => exact hlab e.o sp hp
  have e0 : ∀ x, pend S.s3 (([] : List Req) ++ (World.enter O st trace).frames) x = some [] := fun _ => rfl
  have key : RunS (gul := gul) { World.enter O st trace with store := mF } S.s3 (jmp0 S.nex.th.there) [] =
      RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there) Lw := by
    refine RunS_prepK2 (s := S.s1) (s' := S.s3) hok hStable K hunp S.nex.th.there hP.th_blk hso
      (World.enter O st trace) mF Lw [] ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [hsoft3 x, hx]; rfl
    · intro x e he J hJ'
      obtain ⟨G, hG0, hkb, hcut⟩ := hwk.cut x e he
      have hG0' : pend S.s1 Lw x = some G := hG0
      have hGreg : ∀ y, TReg G y → y ∈ lazyRegs S.nex.laz := fun y hy => by
        obtain ⟨q, hq, hr⟩ := treg_pend hG0' hy; exact hLreg q hq y hr
      refine softX_respKRG (KB := KB x) (K := K x) (G := G) (R := RR x) hStable O gul he
        (by rw [hsoft3 x, he]; rfl) (fun y _ => unproxy_congr (hcond3 _)) ?hp
        (fun y hy => unproxy_lt hok (hok.soft.req x e he y hy).1)
        (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk)
        (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) ?hpend
        (fun y hy => (hP.regs y (hGreg y hy)).2) ?hR
        (fun q hq => (hkb q hq).imp id (fun h => Nat.le_trans hre h.1)) ?hK (hwk.kp x)
        (fun m y v hm hy => by obtain ⟨z, hz, hy⟩ := hy; exact hwk.rp x z hz y hy m v hm) ?hGr ?hGp J hJ'
      case hp =>
        show pend S.s1 (Lw ++ (World.enter O st trace).frames) x = _
        rw [e0 x, hfr, List.append_nil, hG0']
        simp
      case hpend =>
        intro ts hts t ht
        rw [e0 x] at hts; cases hts; cases ht
      case hR =>
        intro a' hPa
        obtain ⟨AR, h1, h2, h3⟩ := hcut (unproxy S.s3.g.cond) a' (fun r hr =>
          unproxy_fix (by rw [hcond3]; exact cond_none_of_ge hok (hreg r hr).1)) hPa
        exact ⟨AR, h1, fun y hy => (h2 y hy).imp id (fun h => Nat.le_trans hre h.1), h3⟩
      case hK =>
        intro m hm
        rw [hKdef]
        exact hwk.ksem x e he m hm
      case hGr =>
        rintro y ⟨t, ht, hy⟩ z hz
        obtain ⟨q, hq, p, hp, hpo, hn⟩ := pend_regsB hG0' t ht
        rw [hn] at hy
        rcases hLm q hq with ⟨ho, _⟩ | ⟨e', he', ho, hs⟩
        · rw [ho, hno] at hp; cases hp
        · exact hpc e' he' p (by rw [← ho]; exact hp) e (by rw [hpo]; exact he) z hz y (by rw [← hs]; exact hy)
      case hGp =>
        intro ts hts y _ hy
        obtain ⟨t, ht, _⟩ := hy
        rw [e0 x] at hts; cases hts; cases ht
    · intro x _ hxs hxb st' tr a a' hA hp
      have hsem : OpsSem S.s1.g.re (fun a => Holds S.nedF subj a) (K x) (Lw.filter (·.o == x)) := by
        rw [hKdef]; exact hwk.sem x hxs (hok.not_label hxb)
      refine entryRel_of_sem hsem O gul st' tr _ [] [] a a' hA (fun y hy => ?_) ?_
      · cases hy; exact hp
      · rw [hfr, List.append_nil]; rfl
    · intro x e he st' tr a a' hA hp
      have hf : Lw.filter (·.o == x) = [] := filter_o_nil (fun q hq e' => by
        rw [← e', hQs q hq] at he; cases he)
      refine entryRel_of_sem (@OpsSem.nil _ _ S.s1.g.re (fun a => Holds S.nedF subj a)) O gul st' tr _ [] [] a a' hA (fun y hy => ?_) ?_
      · cases hy; exact hp
      · rw [hfr, List.append_nil, hf]; rfl
    · have hsem : OpsSem S.s1.g.re (fun a => Holds S.nedF subj a) (K S.nex.th.there)
          (Lw.filter (·.o == S.nex.th.there)) := by
        rw [hKdef]; exact hwk.sem S.nex.th.there hso hno
      refine entryRel_of_sem hsem O gul st trace _ [] [] HoonMap.empty mF hAg (fun y hy => ?_) ?_
      · cases hy; exact hHolds
      · rw [hfr, List.append_nil]; rfl
  -- the requests in one form
  have hreq : RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there)
      (about subj S.nex.th.there S.nex.laz (glue Lw)) =
      RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there) Lw := by
    refine RunS_reqEqU _ _ (reqEq_glue hRf hP.nodup) ?_
    rw [labsU_unform, labsU_unform, about_unform, hRf.map_unform]
  refine ⟨glue Lw, fun r hr => ⟨r, ?_, rfl⟩⟩
  rw [jmp0_of_args S.nex.th S.th_args] at hr
  rw [← hreq] at key
  exact key.trans hr

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.WkC.append
#print axioms Formalization.SkaModel.RunSpec.walkC
#print axioms Formalization.SkaModel.RunSpec.coerceSim_all
