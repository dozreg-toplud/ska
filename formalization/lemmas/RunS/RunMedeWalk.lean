import lemmas.RunS.RunMedeSoft
import lemmas.RunS.RunOps

/-! # The walk of `+mede` over a need with entries at blocks and at soft labels (track RN1, Opus 5.5, 2026-12-16)

`+walk-lazy` with the gate of `+mede` (Hoon lines 5967 to 5991) over the sure part of a need and its entries.  At
an entry at a block the gate puts ops in front of that block (`mede_gate` of `RunMede.lean`); at an entry at a soft
label it puts immediates in front of the block of the bond of the call, immediates into new registers in front of
the head of the call (`+crash-need`, line 6086), records at the call, and retires the label (`medeGate_soft`).

1. `ImmAt`: immediates that hold after a body.  `OpsSem.immAbove`: immediates into registers from `N` up do
   nothing below `N`.
2. `WkM`: what the walk leaves.  `wkM_block`, `wkM_label`: one gate.  `WkM.append`: two walks.
3. `WkM.ok`, `walkM`: the walk over a need.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Immediates that hold after a body -/

/-- After the ops `K` run and go on, the registers of `H` hold their nouns. -/
def ImmAt (K : List Pole) (H : List (Nat × Noun)) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (m : Regs) (tr : Trace) (z : Noun) (a : Regs) (tr' : Trace)
    (st' : σ), runOps O scry st m tr K = some (Tone.zero z, a, tr', st') → ∀ q ∈ H, read q.1 a = some q.2

theorem ImmAt.nil (K : List Pole) : ImmAt K [] := by
  intro σ O scry st m tr z a tr' st' h q hq
  cases hq

theorem wr_get_mem : ∀ (K : List (Nat × Noun)) (m : Regs), (K.map (·.1)).Nodup → ∀ q ∈ K,
    HoonMap.get (wr K m) q.1 = some (some q.2)
  | [], _, _, q, hq => by cases hq
  | y :: K, m, hnd, q, hq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    show HoonMap.get (wr K (HoonMap.put m y.1 (some y.2))) q.1 = _
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [(wr_loc K).out _ _ (fun ⟨z, hz, e⟩ => hnd.1 (by rw [← e]; exact List.mem_map_of_mem hz)),
        HoonMap.get_put, if_pos rfl]
    · exact wr_get_mem K _ hnd.2 q hq

theorem ImmAt.immOps {H : List (Nat × Noun)} (hnd : (H.map (·.1)).Nodup) : ImmAt (immOps H) H := by
  intro σ O scry st m tr z a tr' st' h q hq
  rw [runOps_lopS O scry st tr _ m _ (lopS_immOps H m)] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -, -⟩ := h
  unfold read
  rw [wr_get_mem H m hnd q hq]

/-- **Two bodies one after the other**: the immediates of the one that runs first hold after both, when the other
names none of their registers. -/
theorem ImmAt.append {K1 K2 : List Pole} {H1 H2 : List (Nat × Noun)} (h1 : ImmAt K1 H1) (h2 : ImmAt K2 H2)
    (hd : ∀ p ∈ K1, ∀ x ∈ Opt.poleRegs p, ∀ q ∈ H2, x ≠ q.1) : ImmAt (K2 ++ K1) (H2 ++ H1) := by
  intro σ O scry st m tr z a tr' st' h q hq
  rw [runOps_append] at h
  cases e2 : runOps O scry st m tr K2 with
  | none => rw [e2] at h; cases h
  | some x =>
    rw [e2] at h
    obtain ⟨t2, a2, tr2, st2⟩ := x
    cases t2 with
    | zero z2 =>
      simp only [Option.bind_some] at h
      rcases List.mem_append.1 hq with hq | hq
      · have r2 := h2 O scry st m tr z2 a2 tr2 st2 e2 q hq
        have w := (runOps_wrote K1 st2 a2 tr2 _ a tr' st' h).1 q.1 (fun hm => by
          obtain ⟨p, hp, hd'⟩ := List.mem_filterMap.1 hm
          exact hd p hp q.1 (aliasDst_mem hd') q hq rfl)
        unfold read at r2 ⊢
        rw [w]
        exact r2
      · exact h1 O scry st2 a2 tr2 z a tr' st' h q hq
    | one b => simp at h
    | two b => simp at h

/-- Immediates into registers from `N` up do nothing below `N`. -/
theorem OpsSem.immAbove {N : Nat} {H : List (Nat × Noun)} (hH : ∀ q ∈ H, N ≤ q.1) :
    OpsSem N (fun _ => True) (immOps H) [] := by
  intro σ O scry st tr m m' hA _
  rw [fills_nil]
  refine ⟨wr H m', runOps_lopS O scry st tr _ m' _ (lopS_immOps H m'), fun x hx => ?_, trivial⟩
  rw [(wr_loc H).out m' x (fun ⟨q, hq, e⟩ => by have := hH q hq; omega)]
  exact hA x hx

theorem OpsSem.nil' (N : Nat) (P : Regs → Prop) {L : List Req} (h : L = []) : OpsSem N P [] L := by
  subst h; exact OpsSem.nil N P

/-- Immediates into registers that `u` leaves are themselves after `u`. -/
theorem immOps_ren {u : Nat → Nat} {L : List (Nat × Noun)} (hL : ∀ q ∈ L, u q.1 = q.1) :
    (immOps L).map (renPole u) = immOps L := by
  unfold immOps
  rw [List.map_map]
  exact List.map_congr_left (fun q hq => by simp [renPole, hL q hq])

theorem mem_immOps {L : List (Nat × Noun)} {p : Pole} (h : p ∈ immOps L) : ∃ q ∈ L, p = Pole.imm q.2 q.1 := by
  obtain ⟨q, hq, e⟩ := List.mem_map.1 h
  exact ⟨q, hq, e.symm⟩

/-! ## 2. What the walk of `+mede` leaves -/

/-- The block `x` holds no request of `L`, and is neither the block of the bond nor the head of the call of a soft
label of `L`. -/
def Untouched (s : GenSf TM) (L : List Req) (x : Nat) : Prop :=
  ∀ q ∈ L, q.o ≠ x ∧ ∀ p, HoonMap.get s.sofp q.o = some p → p.o ≠ x ∧
    ∀ c, HoonMap.get s.soft p.o = some c → c.head ≠ x

/-- **What the walk of `+mede` leaves** over the requests `L` (about one constant), from `s` to `s'`: the ops `K x`
in front of each block `x`; among them the immediates `H x` into new registers (in front of the head of a soft
call); in front of the block of the bond of the call `o` exactly the immediates `KB o`; the records `R o` at the
call `o`.  At a block that is no block of a bond the ops do what the requests of `L` there do, and leave `H x`
holding their nouns.  The labels of `L` are retired.  The records of the call `o` take apart, once the immediates
in front of its head hold, nouns whose cut is the cut of the nouns of the requests of `L` at its labels, up to
`KB o` (`CutRel`).  `cond.gen` is the same. -/
structure WkM (N : Nat) (s s' : GenSf TM) (L : List Req) (K : Nat → List Pole) (H KB : Nat → List (Nat × Noun))
    (R : Nat → List Rec) : Prop where
  prep : Prep K s.g { s'.g with cond := s.g.cond }
  cond : ∀ k, HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  regs : ∀ x, ∀ p ∈ K x, ∀ r ∈ Opt.poleRegs p, r < s'.g.re
  nil : ∀ x, Untouched s L x → K x = []
  sem : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s.sofp x = none →
    OpsSem N (fun _ => True) ((K x).map (renPole (unproxy s.g.cond))) (L.filter (·.o == x))
  imm : ∀ x, HoonMap.get s.soft x = none → ImmAt ((K x).map (renPole (unproxy s.g.cond))) (H x)
  hreg : ∀ x, ∀ q ∈ H x, s.g.re ≤ q.1 ∧ q.1 < s'.g.re
  bond : ∀ o e, HoonMap.get s.soft o = some e → (K o).map (renPole (unproxy s.g.cond)) = immOps (KB o)
  kbh : ∀ o x, ∀ q ∈ KB o, ∀ q' ∈ H x, q.1 ≠ q'.1
  sofp : ∀ l, HoonMap.get s'.sofp l = if l ∈ L.map (·.o) then none else HoonMap.get s.sofp l
  soft : ∀ o, HoonMap.get s'.soft o = (HoonMap.get s.soft o).map fun e => { e with req := R o ++ e.req }
  rnil : ∀ o, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o ≠ o) → R o = [] ∧ KB o = []
  rreg : ∀ o, ∀ x ∈ R o, x.1 < s'.g.re ∧ ∀ r ∈ flattenNeed x.2.1, r < s'.g.re
  cut : ∀ o e, HoonMap.get s.soft o = some e → ∃ G, pend s L o = some G ∧
    (∀ q ∈ KB o, TReg G q.1 ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re)) ∧
    ∀ a', (∀ q ∈ H e.head, read q.1 a' = some q.2) →
      ∃ AR, (R o).reverse.mapM (takeRec (unproxy s.g.cond) a') = some AR ∧
        (∀ x, TReg AR x → TReg G x ∨ (s.g.re ≤ x ∧ x < s'.g.re)) ∧
        CutRel (flattenNeed e.ned) (KB o) (cutAll e.sur e.b.less G) (cutAll e.sur e.b.less AR)

namespace WkM

variable {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole} {H KB : Nat → List (Nat × Noun)}
  {R : Nat → List Rec}

theorem re_le (w : WkM N s s' L K H KB R) : s.g.re ≤ s'.g.re := w.prep.re_le
theorem drop (w : WkM N s s' L K H KB R) : s'.g.drop = s.g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this
theorem tags (w : WkM N s s' L K H KB R) : s'.g.tags = s.g.tags := by
  have := congrArg Gen.tags w.prep.rest; exact this
theorem bo (w : WkM N s s' L K H KB R) : s'.g.bo = s.g.bo := by
  have := congrArg Gen.bo w.prep.rest; exact this

theorem unp (w : WkM N s s' L K H KB R) : unproxy s'.g.cond = unproxy s.g.cond :=
  funext fun y => unproxy_congr (w.cond y)

/-- A soft call of the state after a walk is one of the state before, with the records of the walk. -/
theorem soft_some (w : WkM N s s' L K H KB R) {o : Nat} {e : SoftCall} (he : HoonMap.get s'.soft o = some e) :
    ∃ e0, HoonMap.get s.soft o = some e0 ∧ e = { e0 with req := R o ++ e0.req } := by
  rw [w.soft] at he
  cases hs : HoonMap.get s.soft o with
  | none => rw [hs] at he; cases he
  | some e0 =>
    rw [hs] at he
    simp only [Option.map_some, Option.some.injEq] at he
    exact ⟨e0, rfl, he.symm⟩

theorem soft_none (w : WkM N s s' L K H KB R) {o : Nat} (h : HoonMap.get s.soft o = none) :
    HoonMap.get s'.soft o = none := by
  rw [w.soft, h]; rfl

end WkM

/-- **The gate of `+mede` at an entry at a block** that is no soft label and no block of a bond: the walk of
`mede_gate`, no record. -/
theorem wkM_block {N : Nat} (k : Noun) {x : Nat} {su : Sure LS} {s s' : GenSf TM}
    (h : medeGateS k x su s = some ((), s')) (hx : HoonMap.get s.sofp x = none) (hxs : HoonMap.get s.soft x = none)
    (hw : WalkPre N s.g [⟨x, su, k, whole⟩]) :
    ∃ K, WkM N s s' [⟨x, su, k, whole⟩] K (fun _ => []) (fun _ => []) (fun _ => []) := by
  obtain ⟨e1, e2, h0⟩ := twin_medeGate (D := fun y => y = x) k x su rfl s () s' h (fun o ho => by rw [ho]; exact hx)
  obtain ⟨⟨fe, K, hfe, w⟩, -⟩ := mede_gate N k x su s.g s'.g h0 trivial hw
  subst hfe
  have hcond : ∀ k0, HoonMap.get s'.g.cond k0 = HoonMap.get s.g.cond k0 := by
    intro k0
    cases hc : HoonMap.get s'.g.cond k0 with
    | some e0 =>
      rcases w.cond_new k0 e0 hc with h' | ⟨_, _, _, _, _, hQ, _⟩
      · exact h'.symm
      · exact hQ.elim
    | none =>
      cases hc0 : HoonMap.get s.g.cond k0 with
      | none => rfl
      | some e0 =>
        have := w.cond_old k0 (hw.ck k0 e0 hc0)
        rw [hc, hc0] at this
        cases this
  have hU : unproxy s'.g.cond = unproxy s.g.cond := funext fun y => unproxy_congr (hcond y)
  have hfil : ∀ y, y ≠ x → ([⟨x, su, k, whole⟩] : List Req).filter (·.o == y) = [] := fun y hy =>
    filter_o_nil (fun q hq => by rw [List.mem_singleton.1 hq]; exact Ne.symm hy)
  refine ⟨K, ⟨w.prep, hcond, w.regs, fun y hy => w.nil y (hfil y (hy _ (List.mem_singleton_self _)).1.symm),
    fun y _ _ => (by rw [← hU]; exact w.sem y), fun _ _ => ImmAt.nil _, fun _ q hq => (by cases hq),
    fun o e he => ?_, fun _ _ q hq => (by cases hq), fun l => ?_, fun o => ?_, fun _ _ => ⟨rfl, rfl⟩,
    fun _ y hy => (by cases hy), fun o e he => ?_⟩⟩
  · have ho : o ≠ x := fun e' => by rw [e', hxs] at he; cases he
    rw [w.nil o (hfil o ho)]
    rfl
  · rw [e2]
    by_cases hl : l ∈ ([⟨x, su, k, whole⟩] : List Req).map (·.o)
    · rw [if_pos hl]
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
      rw [hl]; exact hx
    · rw [if_neg hl]
  · rw [e1]
    cases HoonMap.get s.soft o <;> rfl
  · have hpend : pend s [⟨x, su, k, whole⟩] o = some [] := by
      unfold pend
      rw [atBond_nil (fun q hq p hp => by rw [List.mem_singleton.1 hq] at hp; rw [hx] at hp; cases hp)]
      rfl
    refine ⟨[], hpend, fun q hq => (by cases hq), fun a' _ => ⟨[], rfl, fun y ⟨t, ht, _⟩ => (by cases ht), ?_⟩⟩
    rw [cutAll_nil]
    exact CutRel.nil_some _ ⟨[], []⟩

/-- **The gate of `+mede` at an entry at a soft label**: immediates in front of the block of the bond and of the
head of the call, records at the call, the label retired (`medeGate_soft`). -/
theorem wkM_label {N : Nat} (k : Noun) {l : Nat} {su : Sure LS} {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall}
    (h : medeGateS k l su s = some ((), s')) (hok : StOK s) (hN : N ≤ s.g.re)
    (hp : HoonMap.get s.sofp l = some sp) (hc : HoonMap.get s.soft sp.o = some c)
    (hne : c.head ≠ sp.o) (hhs : HoonMap.get s.soft c.head = none) (hnl : noLax su.ned = true)
    (hnd : (flattenNeed su.ned).Nodup) (hlt : ∀ x ∈ flattenNeed su.ned, x < N)
    (hnc : ∀ x ∈ flattenNeed su.ned, HoonMap.get s.g.cond x = none) :
    ∃ K H KB R, WkM N s s' [⟨l, su, k, whole⟩] K H KB R := by
  obtain ⟨KB, KH, R, g⟩ := medeGate_soft (flattenNeed c.ned) c.sur c.b.less h hok.nodrop hp hc hne hnl hnd
    (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hN) (fun r hr => (hok.soft.regs sp.o c hc).1 r hr)
  have hrest := g.prep.rest
  have hcond : s'.g.cond = s.g.cond := by rw [hrest]
  have hre : s.g.re ≤ s'.g.re := g.prep.re_le
  have hD : ∀ x, (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) → unproxy s.g.cond x = x ∧ x < s'.g.re := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨unproxy_fix (hnc x hx), by have := hlt x hx; omega⟩
    · exact ⟨unproxy_fix (cond_none_of_ge hok hx.1), hx.2⟩
  have hKB : (immOps KB).map (renPole (unproxy s.g.cond)) = immOps KB :=
    immOps_ren (fun q hq => (hD _ (g.kb q hq)).1)
  have hKH : (immOps KH).map (renPole (unproxy s.g.cond)) = immOps KH :=
    immOps_ren (fun q hq => (hD _ (Or.inr (g.kh q hq))).1)
  have hso : sp.o ≠ c.head := Ne.symm hne
  have hg : ({ s'.g with cond := s.g.cond } : Gen TM) = s'.g := by rw [← hcond]
  have hfil : ∀ y, HoonMap.get s.sofp y = none → ([⟨l, su, k, whole⟩] : List Req).filter (·.o == y) = [] :=
    fun y hy => filter_o_nil (fun q hq => by
      rw [List.mem_singleton.1 hq]
      intro e; rw [← e, hp] at hy; cases hy)
  refine ⟨fun y => if y = sp.o then immOps KB else if y = c.head then immOps KH else [],
    fun y => if y = c.head then KH else [], fun o => if o = sp.o then KB else [],
    fun o => if o = sp.o then R else [], ⟨by rw [hg]; exact g.prep, fun k0 => by rw [hcond], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- regs
  · intro x p hp r hr
    by_cases h1 : x = sp.o
    · rw [if_pos h1] at hp
      obtain ⟨q, hq, rfl⟩ := mem_immOps hp
      simp only [Opt.poleRegs, List.mem_singleton] at hr
      subst hr
      exact (hD _ (g.kb q hq)).2
    · rw [if_neg h1] at hp
      by_cases h2 : x = c.head
      · rw [if_pos h2] at hp
        obtain ⟨q, hq, rfl⟩ := mem_immOps hp
        simp only [Opt.poleRegs, List.mem_singleton] at hr
        subst hr
        exact (g.kh q hq).2
      · rw [if_neg h2] at hp; cases hp
  -- nil
  · intro x hx
    obtain ⟨_, hx2⟩ := hx _ (List.mem_singleton_self _)
    obtain ⟨h1, h2⟩ := hx2 sp hp
    simp only [if_neg (Ne.symm h1), if_neg (Ne.symm (h2 c hc))]
  -- sem
  · intro x hxs hxp
    have h1 : x ≠ sp.o := fun e => by rw [e, hc] at hxs; cases hxs
    rw [hfil x hxp]
    simp only [if_neg h1]
    rcases Classical.em (x = c.head) with h2 | h2
    · simp only [if_pos h2]
      rw [hKH]
      exact @OpsSem.immAbove N KH (fun q hq => Nat.le_trans hN (g.kh q hq).1)
    · simp only [if_neg h2]
      exact @OpsSem.nil N _
  -- imm
  · intro x hxs
    have h1 : x ≠ sp.o := fun e => by rw [e, hc] at hxs; cases hxs
    simp only [if_neg h1]
    rcases Classical.em (x = c.head) with h2 | h2
    · simp only [if_pos h2]
      rw [hKH]
      exact @ImmAt.immOps KH g.khnd
    · simp only [if_neg h2]
      exact @ImmAt.nil _
  -- hreg
  · intro x q hq
    by_cases h2 : x = c.head
    · rw [if_pos h2] at hq; exact g.kh q hq
    · rw [if_neg h2] at hq; cases hq
  -- bond
  · intro o e he
    by_cases h1 : o = sp.o
    · simp only [if_pos h1]; exact hKB
    · have h2 : o ≠ c.head := fun e' => by rw [e', hhs] at he; cases he
      simp only [if_neg h1, if_neg h2]; rfl
  -- kbh
  · intro o x q hq q' hq'
    by_cases h1 : o = sp.o
    · rw [if_pos h1] at hq
      by_cases h2 : x = c.head
      · rw [if_pos h2] at hq'
        exact Nat.ne_of_lt (g.kbkh q hq q' hq')
      · rw [if_neg h2] at hq'; cases hq'
    · rw [if_neg h1] at hq; cases hq
  -- sofp
  · intro y
    rw [g.sofp, HoonMap.get_del]
    by_cases hy : y = l
    · rw [if_pos hy, if_pos (by rw [hy]; exact List.mem_singleton_self _)]
    · rw [if_neg hy, if_neg (by simp only [List.map_cons, List.map_nil, List.mem_singleton]; exact hy)]
  -- soft
  · intro y
    rw [g.soft y]
    by_cases h1 : y = sp.o
    · rw [if_pos h1, h1, hc]
      simp only [if_true, Option.map_some]
    · rw [if_neg h1]
      simp only [if_neg h1]
      cases HoonMap.get s.soft y <;> rfl
  -- rnil
  · intro o ho
    have h1 : sp.o ≠ o := ho _ (List.mem_singleton_self _) sp hp
    constructor <;> simp [Ne.symm h1]
  -- rreg
  · intro o x hx
    by_cases h1 : o = sp.o
    · rw [if_pos h1] at hx
      obtain ⟨⟨q, hq, e⟩, hr⟩ := g.recs x hx
      refine ⟨by rw [← e]; exact (g.kh q hq).2, fun r hr' => (hD _ (hr r hr')).2⟩
    · rw [if_neg h1] at hx; cases hx
  -- cut
  · intro o e he
    by_cases h1 : o = sp.o
    · subst h1
      rw [hc] at he
      cases he
      have hq : HoonMap.get s.sofp (⟨l, su, k, whole⟩ : Req).o = some sp := hp
      have hpend : pend s [⟨l, su, k, whole⟩] sp.o =
          some [⟨k, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩] := by
        rw [pend_one, atBond_at hq, takePend_at hq]
        simp [hnl]
      have hT : ∀ x, TReg [⟨k, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩] x ↔ x ∈ flattenNeed su.ned := by
        intro x
        constructor
        · rintro ⟨t, ht, hx⟩; rw [List.mem_singleton.1 ht] at hx; exact hx
        · intro hx; exact ⟨_, List.mem_singleton_self _, hx⟩
      refine ⟨_, hpend, fun q hq => ?_, fun a' ha' => ?_⟩
      · simp only [if_true] at hq
        rcases g.kb q hq with h' | h'
        · exact Or.inl ((hT _).2 h')
        · exact Or.inr h'
      · simp only [if_true]
        obtain ⟨AR, hAR, hr, cr⟩ := g.cut (unproxy s.g.cond) a' (fun q hq =>
          ⟨(hD _ (Or.inr (g.kh q hq))).1, by
            have := ha' q (by simp only [if_true]; exact hq)
            exact this⟩)
        refine ⟨AR, hAR, fun x ⟨t, ht, hx⟩ => ?_, CutRel.one cr⟩
        rcases hr t ht x hx with h' | h'
        · exact Or.inl ((hT _).2 h')
        · exact Or.inr h'
    · have hpend : pend s [⟨l, su, k, whole⟩] o = some [] := by
        unfold pend
        rw [atBond_nil (fun q hq p hp' => by
          rw [List.mem_singleton.1 hq] at hp'
          rw [hp] at hp'
          cases hp'
          exact Ne.symm h1)]
        rfl
      refine ⟨[], hpend, fun q hq => (by rw [if_neg h1] at hq; cases hq), fun a' _ => ⟨[], (by rw [if_neg h1]; rfl),
        fun y ⟨t, ht, _⟩ => (by cases ht), ?_⟩⟩
      rw [if_neg h1, cutAll_nil]
      exact CutRel.nil_some _ ⟨[], []⟩

end Formalization.SkaModel.RunSpec
