import proofs.Sound.Run.RunNormLook
import proofs.Sound.Run.RunMedeSoft
import proofs.Sound.Run.RunOnceMede
import proofs.Sound.Run.RunShapeMede
import proofs.Sound.Run.RunFitsHalf
import proofs.Sound.Run.RunOps
import proofs.Sound.Run.RunBondStep
import proofs.Sound.Run.RunRecW
import proofs.Sound.Run.RunEpiPath

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The walk of `+mede` over a need with entries at blocks and at soft labels

`+walk-lazy` with the gate of `+mede` over the sure part of a need and its entries.  At
an entry at a block the gate puts ops in front of that block (`mede_gate` of `RunMede.lean`); at an entry at a soft
label it puts immediates in front of the block of the bond of the call, immediates into new registers in front of
the head of the call (`+crash-need`), records at the call, and retires the label (`medeGate_soft`).

1. `ImmAt`: immediates that hold after a body.  `OpsSem.immAbove`: immediates into registers from `N` up do
   nothing below `N`.
2. `WkM`: what the walk leaves.  `wkM_block`, `wkM_label`: one gate.  `WkM.append`: two walks.
3. `WkM.ok`, `walkM`: the walk over a need.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Immediates that hold after a body -/

/-- The ops `K` do not end in a call, and after they run and go on, the registers of `H` hold their nouns. -/
def ImmAt (K : List Pole) (H : List (Nat × Noun)) : Prop :=
  endsPlain K = true ∧ ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (m : Regs) (tr : Trace) (z : Noun) (a : Regs) (tr' : Trace)
    (st' : σ), runOps O scry st m tr K = some (Tone.zero z, a, tr', st') → ∀ q ∈ H, read q.1 a = some q.2

theorem ImmAt.nil (K : List Pole) (hK : endsPlain K = true) : ImmAt K [] := by
  refine ⟨hK, ?_⟩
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
        HoonMap.get_put, ite_eq_left rfl]
    · exact wr_get_mem K _ hnd.2 q hq

/-- Immediates are plain ops. -/
theorem immOps_plain (H : List (Nat × Noun)) : PlainOps (immOps H) :=
  PlainOps.map _ _ (fun _ _ => rfl)

theorem ImmAt.immOps {H : List (Nat × Noun)} (hnd : (H.map (·.1)).Nodup) : ImmAt (immOps H) H := by
  refine ⟨(immOps_plain H).ends, ?_⟩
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
  refine ⟨endsPlain_app h1.1 h2.1, ?_⟩
  intro σ O scry st m tr z a tr' st' h q hq
  rw [runOps_append_end O scry K2 h2.1] at h
  cases e2 : runOps O scry st m tr K2 with
  | none => rw [e2] at h; cases h
  | some x =>
    rw [e2] at h
    obtain ⟨t2, a2, tr2, st2⟩ := x
    cases t2 with
    | zero z2 =>
      simp only [Option.bind_some] at h
      rcases List.mem_append.1 hq with hq | hq
      · have r2 := h2.2 O scry st m tr z2 a2 tr2 st2 e2 q hq
        have w := (runOps_wrote K1 st2 a2 tr2 _ a tr' st' h).1 q.1 (fun hm => by
          obtain ⟨p, hp, hd'⟩ := List.mem_filterMap.1 hm
          exact hd p hp q.1 (aliasDst_mem hd') q hq rfl)
        unfold read at r2 ⊢
        rw [w]
        exact r2
      · exact h1.2 O scry st2 a2 tr2 z a tr' st' h q hq
    | one b => simp at h
    | two b => simp at h

/-- Immediates into registers from `N` up do nothing below `N`. -/
theorem OpsSem.immAbove {N : Nat} {H : List (Nat × Noun)} (hH : ∀ q ∈ H, N ≤ q.1) :
    OpsSem N (fun _ => True) (immOps H) [] := by
  refine ⟨(immOps_plain H).ends, ?_⟩
  intro σ O scry st tr m m' hA _
  rw [fills_nil]
  refine ⟨wr H m', runOps_lopS O scry st tr _ m' _ (lopS_immOps H m'), fun x hx => ?_, trivial⟩
  rw [(wr_loc H).out m' x (fun ⟨q, hq, e⟩ => by have := hH q hq; omega)]
  exact hA x hx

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
  /-- a register of the need of a record is below `N` and a register of a request of `L` (for the clause `req_old` of
  `PostN`), or new, and is no register of an immediate in front of a head (it may receive a noun at the block of the
  bond) -/
  rh : ∀ o, ∀ z ∈ R o, ∀ r ∈ flattenNeed z.2.1,
    ((r < N ∧ ∃ q ∈ L, r ∈ flattenNeed q.sur.ned) ∨ (s.g.re ≤ r ∧ r < s'.g.re)) ∧ ∀ x, ∀ q' ∈ H x, r ≠ q'.1
  cut : ∀ o e, HoonMap.get s.soft o = some e → ∃ G, pend s L o = some G ∧
    (∀ q ∈ KB o, TReg G q.1 ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re)) ∧
    ∀ a', (∀ q ∈ H e.head, read q.1 a' = some q.2) →
      ∃ AR, (R o).reverse.mapM (takeRec (unproxy s.g.cond) a') = some AR ∧
        (∀ x, TReg AR x → TReg G x ∨ (s.g.re ≤ x ∧ x < s'.g.re)) ∧
        CutRel (List.range N) (KB o) (cutAll e.sur e.b.less G) (cutAll e.sur e.b.less AR)
  /-- an op put in front defines a register that is no proxy, new or a register of a request of `L` (for (DEFS)) -/
  dfs : ∀ x, ∀ p ∈ K x, ∀ d, Opt.aliasDst p = some d →
    HoonMap.get s.g.cond d = none ∧ (s.g.re ≤ d ∨ d ∈ regsOf L)
  /-- (REQ-SHAPE): a record at the call `o` is of (ENT-SHAPE) against a need and holds no `%lax` when every request of
  `L` at a soft label of the call is and does -/
  rsh : ∀ o cn, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o →
      ShapeE cn p.node q.sur.ned p.pre ∧ noLax q.sur.ned = true) →
    ∀ x ∈ R o, ShapeE cn x.2.2.1 x.2.1 x.2.2.2 ∧ noLax x.2.1 = true
  /-- (REQ-NODES): the nodes of the records at a call are apart, and a node that is apart from the node of every soft
  label of `L` of the call is apart from the node of every record at it -/
  rnd : NodesOK s.sofp → ∀ o, (R o).Pairwise (fun a b => NApart a.2.2.1 b.2.2.1) ∧
    ∀ m, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o → NApart p.node m) →
      ∀ x ∈ R o, NApart x.2.2.1 m
  /-- (BOND-POS): a record at the call `o` is at the node 0, or at or under the node of a soft label of `L` of the call -/
  rsb : ∀ o, ∀ x ∈ R o, ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧
    (x.2.2.1 = 0 ∨ x.2.2.1 = p.node ∨ (p.node ≠ 0 ∧ under p.node x.2.2.1))
  /-- (BOND-POS): no immediate in front of the block of a bond is into a register of the need of a record at the call -/
  kbr : ∀ o, ∀ q ∈ KB o, ∀ z ∈ R o, q.1 ∉ flattenNeed z.2.1
  /-- (BOND-POS): a record at the call `o` is at the node 0, or at a prefix that is not 0, or under the node of a soft
  label of `L` of the call whose prefix is 0 -/
  rpr : ∀ o, ∀ x ∈ R o, x.2.2.1 = 0 ∨ x.2.2.2 ≠ 0 ∨ ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧
    p.pre = 0 ∧ p.node ≠ 0 ∧ under p.node x.2.2.1
  /-- (REC-W): the registers of the needs of the records at a call are distinct, when the registers of the requests of
  `L` are -/
  rdis : (regsOf L).Nodup → ∀ o, ((R o).reverse.flatMap fun x => flattenNeed x.2.1).Nodup
  /-- (REQ-PRE): the prefix of a record is not 0 (`softRel_pre_ne`) -/
  rpre : ∀ o, ∀ x ∈ R o, x.2.2.2 ≠ 0
  /-- (REQ-FITS): a record at the call `o` fits (`+soft-fits` accepts it) against axes that know no register at or above
  `re-gen`, when the need of every request of `L` at a soft label of the call fits at the place of its label
  (`look_rec_fits`, `halvesClosed_fits`) -/
  rfit : ∀ o axs, (∀ r, s.g.re ≤ r → axs.lookup r = none) →
    (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o →
      softFits axs p.node p.pre q.sur.ned 1 = some true) →
    ∀ x ∈ R o, softFits axs x.2.2.1 x.2.2.2 x.2.1 1 = some true
  /-- (REQ-NORM): the need of a record at the call `o` is normal (`NormT`: no `%pair` and no `%both` of two `%none`s)
  when the need of every request of `L` at a soft label of the call is normal and holds no `%lax`
  (`sureRequireLook_norm`, `halvesClosed_norm`) -/
  rnorm : ∀ o, (∀ q ∈ L, ∀ p, HoonMap.get s.sofp q.o = some p → p.o = o →
      noLax q.sur.ned = true ∧ NormT q.sur.ned) → ∀ x ∈ R o, NormT x.2.1
  /-- (ONCE) (the clause of `Wk`): the destinations of the ops of the walk are distinct inside a block, and across the
  blocks of the state (`OnceK` of `RunOnceOps.lean`); the immediates in front of the block of a bond and those in
  front of the head of its call among them -/
  once : (∀ x, (HoonMap.get s.g.blocks x).isSome = true → (opDsts (K x)).Nodup) ∧
    ∀ x y r, (HoonMap.get s.g.blocks x).isSome = true → (HoonMap.get s.g.blocks y).isSome = true →
      r ∈ opDsts (K x) → r ∈ opDsts (K y) → x = y
  /-- (REC-SRC) (for the view pass): the source of a record at a call is the register of an immediate in front of the
  head of the call (`+crash-need`) -/
  rsrc : ∀ o e, HoonMap.get s.soft o = some e → ∀ z ∈ R o, ∃ q ∈ H e.head, q.1 = z.1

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

/-- A walk of `+mede` meets the clause `req_old` of `PostN` for the registers of its requests. -/
theorem reqOld (w : WkM N s s' L K H KB R) : ReqOld s s' (regsOf L) := by
  intro o _ c' hc'
  obtain ⟨c, hc, rfl⟩ := w.soft_some hc'
  refine ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · refine Or.inr (fun r hr => ?_)
    rcases (w.rh o x hx r hr).1 with ⟨_, q, hq, hrq⟩ | h
    · exact Or.inr (List.mem_flatMap.2 ⟨q, hq, hrq⟩)
    · exact Or.inl h.1
  · exact Or.inl hx


/-- (JUMPS) of the walk of `+mede`: it puts ops in front of blocks and requests in the records of the soft
calls, so every block keeps its terminator and every soft call its `out` and kind. -/
theorem noJmp (w : WkM N s s' L K H KB R) {t : Nat} (h : NoJmp s t) : NoJmp s' t := by
  refine ⟨fun o b' hb' => ?_, fun o c' hc' hk => ?_⟩
  · have hb'' : HoonMap.get ({ s'.g with cond := s.g.cond } : Gen TM).blocks o = some b' := hb'
    rw [w.prep.blocks o] at hb''
    cases hg : HoonMap.get s.g.blocks o with
    | none => rw [hg] at hb''; cases hb''
    | some b =>
      rw [hg] at hb''
      simp only [Option.map_some, Option.some.injEq] at hb''
      rw [← hb'']; exact h.blk o b hg
  · rw [w.soft] at hc'
    cases hs : HoonMap.get s.soft o with
    | none => rw [hs] at hc'; cases hc'
    | some c =>
      rw [hs] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      exact h.out o c hs hk

/-- (EPI-DOM) of the walk of `+mede`: every block keeps its terminator, every call its kind and `out`. -/
theorem ej (w : WkM N s s' L K H KB R) (hok : StOK s) (T : Nat → Prop) : EJ s.g.bo s s' T :=
  EJ.finS hok.elt T (fun o => by
      show (HoonMap.get ({ s'.g with cond := s.g.cond } : Gen TM).blocks o).map (·.fin) = _
      rw [w.prep.blocks o]; cases HoonMap.get s.g.blocks o <;> rfl)
    (fun o => by rw [w.soft]; cases HoonMap.get s.soft o <;> rfl)

end WkM

/-- **The gate of `+mede` at an entry at a block** that is no soft label and no block of a bond: the walk of
`mede_gate`, no record. -/
theorem wkM_block {N : Nat} (k : Noun) {x : Nat} {su : Sure LS} {s s' : GenSf TM}
    (h : medeGateS k x su s = some ((), s')) (hx : HoonMap.get s.sofp x = none) (hxs : HoonMap.get s.soft x = none)
    (hw : WalkPre N s.g [⟨x, su, k, whole⟩]) :
    ∃ K, WkM N s s' [⟨x, su, k, whole⟩] K (fun _ => []) (fun _ => []) (fun _ => []) := by
  obtain ⟨e1, e2, h0⟩ := medeGate_noSofp (D := fun y => y = x) k x su rfl s () s' h (fun o ho => by rw [ho]; exact hx)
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
    fun y _ _ => (by rw [← hU]; exact w.sem y), fun y _ => ImmAt.nil _ (by rw [← hU]; exact (w.sem y).1), fun _ q hq => (by cases hq),
    fun o e he => ?_, fun _ _ q hq => (by cases hq), fun l => ?_, fun o => ?_, fun _ _ => ⟨rfl, rfl⟩,
    fun _ y hy => (by cases hy), fun _ y hy => (by cases hy), fun o e he => ?_,
    fun y p hp d hd => by have := w.dfs y p hp d hd; rw [hcond d] at this; exact this,
    fun _ _ _ x hx => (by cases hx), fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩,
    fun _ x hx => (by cases hx), fun _ q hq => (by cases hq), fun _ x hx => (by cases hx),
    fun _ _ => List.nodup_nil, fun _ x hx => (by cases hx), fun _ _ _ _ x hx => (by cases hx), fun _ _ x hx => (by cases hx),
    w.once, fun _ _ _ z hz => (by cases hz)⟩⟩
  · have ho : o ≠ x := fun e' => by rw [e', hxs] at he; cases he
    rw [w.nil o (hfil o ho)]
    rfl
  · rw [e2]
    by_cases hl : l ∈ ([⟨x, su, k, whole⟩] : List Req).map (·.o)
    · rw [ite_eq_left hl]
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
      rw [hl]; exact hx
    · rw [ite_eq_right hl]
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
  obtain ⟨KB, KH, R, g, gsh⟩ := medeGate_soft (List.range N) c.sur c.b.less h hok.nodrop hp hc hne hnl hnd
    (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hN) (fun r hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) hN)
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
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun o0 cn hL x hx => by
      have hx' : x ∈ (if o0 = sp.o then R else []) := hx
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hx'
        obtain ⟨ned', g1, h3, hlk, F, _⟩ := gsh
        exact medeRec_shape cn h3 hlk F (hL _ (List.mem_singleton.2 rfl) sp hp ho.symm) x hx'
      · rw [ite_eq_right ho] at hx'; cases hx'), (fun hNo o0 => by
      by_cases ho : o0 = sp.o
      · simp only [ite_eq_left ho]
        obtain ⟨ned', g1, h3, hlk, F, hpw, _⟩ := gsh
        exact ⟨hpw, fun m hm x hx => F (fun nd _ _ => NApart nd m) (halvesClosed_apart m) (fun _ => Or.inl rfl)
          (fun _ => hm _ (List.mem_singleton.2 rfl) sp hp ho.symm) x hx⟩
      · simp only [ite_eq_right ho]
        exact ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩), (fun o0 x hx => by
      have hx' : x ∈ (if o0 = sp.o then R else []) := hx
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hx'
        obtain ⟨ned', g1, h3, hlk, F, _⟩ := gsh
        refine ⟨_, List.mem_singleton.2 rfl, sp, hp, ho.symm, ?_⟩
        have base : sp.node = 0 ∨ (sp.node ≠ 0 ∧ under sp.node sp.node) := by
          by_cases h0 : sp.node = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, under_refl _⟩
        rcases F (fun nd _ _ => nd = 0 ∨ (sp.node ≠ 0 ∧ under sp.node nd)) (halvesClosed_under sp.node)
          (fun _ => Or.inl rfl) (fun _ => base) x hx' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      · rw [ite_eq_right ho] at hx'; cases hx'), (fun o0 q hq z hz => by
      have hq' : q ∈ (if o0 = sp.o then KB else []) := hq
      have hz' : z ∈ (if o0 = sp.o then R else []) := hz
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hq' hz'
        exact g.apart q hq' z hz'
      · rw [ite_eq_right ho] at hq'; cases hq'), (fun o0 x hx => by
      have hx' : x ∈ (if o0 = sp.o then R else []) := hx
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hx'
        obtain ⟨ned', g1, h3, hlk, F, _⟩ := gsh
        by_cases hpr : sp.node = 0 ∨ sp.pre ≠ 0
        · rcases F (fun nd _ pr => nd = 0 ∨ pr ≠ 0) halvesClosed_pre (fun _ => Or.inl rfl) (fun _ => hpr) x hx' with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · have hn0 : sp.node ≠ 0 := fun e => hpr (Or.inl e)
          have hp0 : sp.pre = 0 := Classical.byContradiction fun e => hpr (Or.inr e)
          rcases F (fun nd _ _ => nd = 0 ∨ (sp.node ≠ 0 ∧ under sp.node nd)) (halvesClosed_under sp.node)
            (fun _ => Or.inl rfl) (fun _ => Or.inr ⟨hn0, under_refl _⟩) x hx' with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨_, List.mem_singleton.2 rfl, sp, hp, ho.symm, hp0, hn0, h'.2⟩)
      · rw [ite_eq_right ho] at hx'; cases hx'), (fun _ o0 => by
      by_cases ho : o0 = sp.o
      · simp only [ite_eq_left ho]
        exact g.rdis
      · simp only [ite_eq_right ho]
        exact List.nodup_nil), (fun o0 x hx => by
      have hx' : x ∈ (if o0 = sp.o then R else []) := hx
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hx'; exact g.rpre x hx'
      · rw [ite_eq_right ho] at hx'; cases hx'), (fun o0 axs hnew hL x hx => by
      have hx' : x ∈ (if o0 = sp.o then R else []) := hx
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hx'
        obtain ⟨ned', g1, h3, hlk, F, _⟩ := gsh
        have hf := sureRequireLook_softFits axs sp.node sp.pre su s.g g1 ned' [] h3 hnew
          (hL _ (List.mem_singleton.2 rfl) sp hp ho.symm)
        exact F _ (halvesClosed_fits axs) (fun e0 => by rw [e0] at hf; exact softFits_zero axs 1 ned' 1 hf)
          (fun _ => hf) x hx'
      · rw [ite_eq_right ho] at hx'; cases hx'), (fun o0 hL x hx => by
      have hx' : x ∈ (if o0 = sp.o then R else []) := hx
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hx'
        obtain ⟨ned', g1, h3, hlk, F, _⟩ := gsh
        have hq := hL _ (List.mem_singleton.2 rfl) sp hp ho.symm
        have hn := sureRequireLook_norm h3 hq.1 hq.2
        exact F (fun _ n _ => NormT n) halvesClosed_norm (fun _ => hn) (fun _ => hn) x hx'
      · rw [ite_eq_right ho] at hx'; cases hx'),
    ((medeGateS_once h hnd (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hN)).once g.prep rfl).1,
    (fun o0 e0 he0 z hz => by
      have hz' : z ∈ (if o0 = sp.o then R else []) := hz
      by_cases ho : o0 = sp.o
      · rw [ite_eq_left ho] at hz'
        rw [ho, hc] at he0
        cases he0
        obtain ⟨⟨q, hq, e⟩, _⟩ := g.recs z hz'
        exact ⟨q, (by show q ∈ (if c.head = c.head then KH else []); rw [ite_eq_left rfl]; exact hq), e⟩
      · rw [ite_eq_right ho] at hz'; cases hz')⟩⟩
  rotate_right 1
  · intro y p hp d hd
    have key : ∀ Q : List (Nat × Noun), p ∈ immOps Q →
        (∀ q ∈ Q, q.1 ∈ flattenNeed su.ned ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re)) →
        HoonMap.get s.g.cond d = none ∧ (s.g.re ≤ d ∨ d ∈ regsOf [(⟨l, su, k, whole⟩ : Req)]) := by
      intro Q hpQ hQ
      obtain ⟨q, hq, rfl⟩ := mem_immOps hpQ
      simp only [Opt.aliasDst, Option.some.injEq] at hd
      subst hd
      rcases hQ q hq with h1 | h1
      · exact ⟨hnc _ h1, Or.inr (by simp [regsOf, h1])⟩
      · exact ⟨cond_none_of_ge hok h1.1, Or.inl h1.1⟩
    have hp' : p ∈ (if y = sp.o then immOps KB else if y = c.head then immOps KH else []) := hp
    by_cases h1 : y = sp.o
    · rw [ite_eq_left h1] at hp'; exact key KB hp' (fun q hq => g.kb q hq)
    · rw [ite_eq_right h1] at hp'
      by_cases h2 : y = c.head
      · rw [ite_eq_left h2] at hp'; exact key KH hp' (fun q hq => Or.inr (g.kh q hq))
      · rw [ite_eq_right h2] at hp'; cases hp'
  -- regs
  · intro x p hp r hr
    by_cases h1 : x = sp.o
    · rw [ite_eq_left h1] at hp
      obtain ⟨q, hq, rfl⟩ := mem_immOps hp
      simp only [Opt.poleRegs, List.mem_singleton] at hr
      subst hr
      exact (hD _ (g.kb q hq)).2
    · rw [ite_eq_right h1] at hp
      by_cases h2 : x = c.head
      · rw [ite_eq_left h2] at hp
        obtain ⟨q, hq, rfl⟩ := mem_immOps hp
        simp only [Opt.poleRegs, List.mem_singleton] at hr
        subst hr
        exact (g.kh q hq).2
      · rw [ite_eq_right h2] at hp; cases hp
  -- nil
  · intro x hx
    obtain ⟨_, hx2⟩ := hx _ (List.mem_singleton_self _)
    obtain ⟨h1, h2⟩ := hx2 sp hp
    simp only [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm (h2 c hc))]
  -- sem
  · intro x hxs hxp
    have h1 : x ≠ sp.o := fun e => by rw [e, hc] at hxs; cases hxs
    rw [hfil x hxp]
    simp only [ite_eq_right h1]
    rcases Classical.em (x = c.head) with h2 | h2
    · simp only [ite_eq_left h2]
      rw [hKH]
      exact @OpsSem.immAbove _ _ N KH (fun q hq => Nat.le_trans hN (g.kh q hq).1)
    · simp only [ite_eq_right h2]
      exact @OpsSem.nil _ _ N _
  -- imm
  · intro x hxs
    have h1 : x ≠ sp.o := fun e => by rw [e, hc] at hxs; cases hxs
    simp only [ite_eq_right h1]
    rcases Classical.em (x = c.head) with h2 | h2
    · simp only [ite_eq_left h2]
      rw [hKH]
      exact @ImmAt.immOps _ _ KH g.khnd
    · simp only [ite_eq_right h2]
      exact @ImmAt.nil _ _ _ rfl
  -- hreg
  · intro x q hq
    by_cases h2 : x = c.head
    · rw [ite_eq_left h2] at hq; exact g.kh q hq
    · rw [ite_eq_right h2] at hq; cases hq
  -- bond
  · intro o e he
    by_cases h1 : o = sp.o
    · simp only [ite_eq_left h1]; exact hKB
    · have h2 : o ≠ c.head := fun e' => by rw [e', hhs] at he; cases he
      simp only [ite_eq_right h1, ite_eq_right h2]; rfl
  -- kbh
  · intro o x q hq q' hq'
    by_cases h1 : o = sp.o
    · rw [ite_eq_left h1] at hq
      by_cases h2 : x = c.head
      · rw [ite_eq_left h2] at hq'
        exact Nat.ne_of_lt (g.kbkh q hq q' hq')
      · rw [ite_eq_right h2] at hq'; cases hq'
    · rw [ite_eq_right h1] at hq; cases hq
  -- sofp
  · intro y
    rw [g.sofp, HoonMap.get_del]
    by_cases hy : y = l
    · rw [ite_eq_left hy, ite_eq_left (by rw [hy]; exact List.mem_singleton_self _)]
    · rw [ite_eq_right hy, ite_eq_right (by simp only [List.map_cons, List.map_nil, List.mem_singleton]; exact hy)]
  -- soft
  · intro y
    rw [g.soft y]
    by_cases h1 : y = sp.o
    · rw [ite_eq_left h1, h1, hc]
      simp only [ite_true, Option.map_some]
    · rw [ite_eq_right h1]
      simp only [ite_eq_right h1]
      cases HoonMap.get s.soft y <;> rfl
  -- rnil
  · intro o ho
    have h1 : sp.o ≠ o := ho _ (List.mem_singleton_self _) sp hp
    constructor <;> simp [Ne.symm h1]
  -- rreg
  · intro o x hx
    by_cases h1 : o = sp.o
    · rw [ite_eq_left h1] at hx
      obtain ⟨⟨q, hq, e⟩, hr⟩ := g.recs x hx
      refine ⟨by rw [← e]; exact (g.kh q hq).2, fun r hr' => (hD _ (hr r hr')).2⟩
    · rw [ite_eq_right h1] at hx; cases hx
  -- rh
  · intro o z hz r hr
    by_cases h1 : o = sp.o
    · rw [ite_eq_left h1] at hz
      refine ⟨?_, fun x q' hq' => ?_⟩
      · rcases (g.recs z hz).2 r hr with h' | h'
        · exact Or.inl ⟨hlt r h', _, List.mem_singleton_self _, h'⟩
        · exact Or.inr h'
      · by_cases h2 : x = c.head
        · rw [ite_eq_left h2] at hq'
          exact Nat.ne_of_lt (g.rkh z hz r hr q' hq')
        · rw [ite_eq_right h2] at hq'; cases hq'
    · rw [ite_eq_right h1] at hz; cases hz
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
      · simp only [ite_true] at hq
        rcases g.kb q hq with h' | h'
        · exact Or.inl ((hT _).2 h')
        · exact Or.inr h'
      · simp only [ite_true]
        obtain ⟨AR, hAR, hr, cr⟩ := g.cut (unproxy s.g.cond) a' (fun q hq =>
          ⟨(hD _ (Or.inr (g.kh q hq))).1, by
            have := ha' q (by simp only [ite_true]; exact hq)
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
      refine ⟨[], hpend, fun q hq => (by rw [ite_eq_right h1] at hq; cases hq), fun a' _ => ⟨[], (by rw [ite_eq_right h1]; rfl),
        fun y ⟨t, ht, _⟩ => (by cases ht), ?_⟩⟩
      rw [ite_eq_right h1, cutAll_nil]
      exact CutRel.nil_some _ ⟨[], []⟩

/-! ## 3. Two walks, and the walk over a need -/

theorem treg_append {A B : List Taken} {x : Nat} : TReg (A ++ B) x ↔ TReg A x ∨ TReg B x := by
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact Or.inl ⟨t, ht, hx⟩
    · exact Or.inr ⟨t, ht, hx⟩
  · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
    · exact ⟨t, List.mem_append.2 (Or.inl ht), hx⟩
    · exact ⟨t, List.mem_append.2 (Or.inr ht), hx⟩

/-- A register of the nouns of the requests at the labels of a call is a register of a request. -/
theorem treg_pend {s : GenSf TM} {L : List Req} {o : Nat} {G : List Taken} (h : pend s L o = some G) {x : Nat}
    (hx : TReg G x) : ∃ q ∈ L, x ∈ flattenNeed q.sur.ned := by
  obtain ⟨t, ht, hx⟩ := hx
  obtain ⟨q, hq, hn⟩ := pend_regs h t ht
  rw [hn] at hx
  exact ⟨q, (List.mem_filter.1 hq).1, hx⟩

/-- The immediates in front of the block of a bond are into registers of the requests or new ones. -/
theorem WkM.kb_lt {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole} {H KB : Nat → List (Nat × Noun)}
    {R : Nat → List Rec} (w : WkM N s s' L K H KB R)
    (hsp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true)
    (hlt : ∀ q ∈ L, ∀ r ∈ flattenNeed q.sur.ned, r < N) :
    ∀ o, ∀ q ∈ KB o, q.1 < N ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re) := by
  intro o q hq
  cases he : HoonMap.get s.soft o with
  | none =>
    rw [(w.rnil o (fun q' _ p hp e => by
      have := hsp _ p hp; rw [e, he] at this; cases this)).2] at hq
    cases hq
  | some e =>
    obtain ⟨G, hG, hkb, _⟩ := w.cut o e he
    rcases hkb q hq with h | h
    · obtain ⟨q', hq', hr⟩ := treg_pend hG h
      exact Or.inl (hlt q' hq' _ hr)
    · exact Or.inr h

/-- **Two walks one after the other**, over requests apart in their registers, at different blocks and labels. -/
theorem WkM.append {N : Nat} {s s1 s2 : GenSf TM} {L1 L2 : List Req} {K1 K2 : Nat → List Pole}
    {H1 H2 KB1 KB2 : Nat → List (Nat × Noun)} {R1 R2 : Nat → List Rec}
    (h1 : WkM N s s1 L1 K1 H1 KB1 R1) (h2 : WkM N s1 s2 L2 K2 H2 KB2 R2) (hok : StOK s) (hN : N ≤ s.g.re)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hlt : ∀ q ∈ L1 ++ L2, ∀ r ∈ flattenNeed q.sur.ned, r < N)
    (hlab : ∀ q ∈ L2, q.o ∉ L1.map (·.o)) :
    WkM N s s2 (L1 ++ L2) (fun x => K2 x ++ K1 x) (fun x => H2 x ++ H1 x) (fun o => KB2 o ++ KB1 o)
      (fun o => R2 o ++ R1 o) := by
  have hre1 := h1.re_le
  have hre2 := h2.re_le
  have hsp : ∀ q ∈ L2, HoonMap.get s1.sofp q.o = HoonMap.get s.sofp q.o := by
    intro q hq
    rw [h1.sofp, ite_eq_right (hlab q hq)]
  have hsp' : ∀ l p, HoonMap.get s1.sofp l = some p → HoonMap.get s.sofp l = some p := by
    intro l p hl
    rw [h1.sofp] at hl
    split at hl
    · cases hl
    · exact hl
  have hss : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true := hok.sofp
  have hss1 : ∀ l p, HoonMap.get s1.sofp l = some p → (HoonMap.get s1.soft p.o).isSome = true := by
    intro l p hl
    have := hss l p (hsp' l p hl)
    rw [h1.soft]
    cases hs : HoonMap.get s.soft p.o with
    | none => rw [hs] at this; cases this
    | some _ => rfl
  have hU1 := h1.unp
  have hlt1 : ∀ q ∈ L1, ∀ r ∈ flattenNeed q.sur.ned, r < N := fun q hq => hlt q (List.mem_append.2 (Or.inl hq))
  have hlt2 : ∀ q ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r < N := fun q hq => hlt q (List.mem_append.2 (Or.inr hq))
  have kb1 := h1.kb_lt hss hlt1
  have kb2 := h2.kb_lt hss1 hlt2
  -- the registers of the ops of the first walk, through the proxies, are below the counter after it
  have hU : ∀ r, r < s1.g.re → unproxy s.g.cond r < s1.g.re := by
    intro r hr
    by_cases hr0 : r < s.g.re
    · exact Nat.lt_of_lt_of_le (unproxy_lt hok hr0) hre1
    · rw [unproxy_fix (cond_none_of_ge hok (Nat.not_lt.1 hr0))]; exact hr
  refine ⟨h1.prep.trans (h2.prep.recond s.g.cond), fun k => (h2.cond k).trans (h1.cond k), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun o cn hL x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · refine h2.rsh o cn (fun q hq p hp ho => hL q (List.mem_append_right _ hq) p ?_ ho) x hx
        have := h1.sofp q.o
        rw [this] at hp
        split at hp
        · cases hp
        · exact hp
      · exact h1.rsh o cn (fun q hq p hp ho => hL q (List.mem_append_left _ hq) p hp ho) x hx), (fun hNo o => by
      have hN1 : NodesOK s1.sofp := hNo.sub hsp'
      obtain ⟨a1, b1⟩ := h1.rnd hNo o
      obtain ⟨a2, b2⟩ := h2.rnd hN1 o
      refine ⟨List.pairwise_append.2 ⟨a2, a1, fun x2 hx2 x1 hx1 => ?_⟩, fun m hm x hx => ?_⟩
      · refine b2 x1.2.2.1 (fun q hq p hp ho =>
          NApart.symm (b1 p.node (fun q1 hq1 p1 hp1 ho1 => ?_) x1 hx1)) x2 hx2
        refine hNo q1.o q.o p1 p hp1 (hsp' _ _ hp) (fun e => ?_) (ho1.trans ho.symm)
        exact hlab q hq (List.mem_map.2 ⟨q1, hq1, e⟩)
      · rcases List.mem_append.1 hx with hx | hx
        · exact b2 m (fun q hq p hp ho => hm q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
        · exact b1 m (fun q hq p hp ho => hm q (List.mem_append_left _ hq) p hp ho) x hx),
    (fun o x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨q, hq, p, hp, ho, hs⟩ := h2.rsb o x hx
        exact ⟨q, List.mem_append_right _ hq, p, hsp' _ _ hp, ho, hs⟩
      · obtain ⟨q, hq, p, hp, ho, hs⟩ := h1.rsb o x hx
        exact ⟨q, List.mem_append_left _ hq, p, hp, ho, hs⟩), (fun o q hq z hz hm => by
      -- a register of an immediate of one walk against the need of a record of the other: the requests of
      -- the two walks are apart in their registers, and the new registers of each walk are its own
      have kq : ∀ (w : Nat → List (Nat × Noun)) (sa sb : GenSf TM) (La : List Req) {Ka Ha Ra}
          (W : WkM N sa sb La Ka Ha w Ra), (∀ l p, HoonMap.get sa.sofp l = some p →
            (HoonMap.get sa.soft p.o).isSome = true) → q ∈ w o →
          (∃ e ∈ La, q.1 ∈ flattenNeed e.sur.ned) ∨ (sa.g.re ≤ q.1 ∧ q.1 < sb.g.re) := by
        intro w sa sb La Ka Ha Ra W hs hq
        cases he : HoonMap.get sa.soft o with
        | none =>
          rw [(W.rnil o (fun q' _ p hp e => by
            have := hs _ p hp; rw [e, he] at this; cases this)).2] at hq
          cases hq
        | some e =>
          obtain ⟨G, hG, hkb, _⟩ := W.cut o e he
          rcases hkb q hq with h | h
          · exact Or.inl (treg_pend hG h)
          · exact Or.inr h
      rcases List.mem_append.1 hq with hq | hq <;> rcases List.mem_append.1 hz with hz | hz
      · exact h2.kbr o q hq z hz hm
      · rcases (h1.rh o z hz _ hm).1 with ⟨hlN, e1, he1, hr1⟩ | hnew1 <;>
          rcases kq KB2 s1 s2 L2 h2 hss1 hq with ⟨e2, he2, hr2⟩ | hnew2
        · exact hap e1 he1 e2 he2 _ hr1 hr2
        · omega
        · have := hlt2 e2 he2 _ hr2; omega
        · omega
      · rcases (h2.rh o z hz _ hm).1 with ⟨hlN, e2, he2, hr2⟩ | hnew2 <;>
          rcases kq KB1 s s1 L1 h1 hss hq with ⟨e1, he1, hr1⟩ | hnew1
        · exact hap e1 he1 e2 he2 _ hr1 hr2
        · omega
        · have := hlt1 e1 he1 _ hr1; omega
        · omega
      · exact h1.kbr o q hq z hz hm), (fun o x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · rcases h2.rpr o x hx with h | h | ⟨q, hq, p, hp, r⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨q, List.mem_append_right _ hq, p, hsp' _ _ hp, r⟩)
      · rcases h1.rpr o x hx with h | h | ⟨q, hq, p, hp, r⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨q, List.mem_append_left _ hq, p, hp, r⟩)), (fun hnd o => by
      have hnd' : (regsOf L1 ++ regsOf L2).Nodup := by rw [← regsOf_append]; exact hnd
      obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hnd'
      show ((R2 o ++ R1 o).reverse.flatMap fun x => flattenNeed x.2.1).Nodup
      rw [List.reverse_append, List.flatMap_append]
      refine List.nodup_append.2 ⟨h1.rdis n1 o, h2.rdis n2 o, fun a ha b hb hab => ?_⟩
      obtain ⟨x1, hx1, ha1⟩ := List.mem_flatMap.1 ha
      obtain ⟨x2, hx2, hb2⟩ := List.mem_flatMap.1 hb
      subst hab
      rcases (h1.rh o x1 (List.mem_reverse.1 hx1) a ha1).1 with ⟨_, e1, he1, hr1⟩ | hnew1 <;>
        rcases (h2.rh o x2 (List.mem_reverse.1 hx2) a hb2).1 with ⟨_, e2, he2, hr2⟩ | hnew2
      · exact hap e1 he1 e2 he2 _ hr1 hr2
      · have := hlt1 e1 he1 _ hr1; omega
      · have := hlt2 e2 he2 _ hr2; omega
      · omega), fun o x hx => (List.mem_append.1 hx).elim (h2.rpre o x) (h1.rpre o x), (fun o axs hnew hL x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h2.rfit o axs (fun r hr => hnew r (Nat.le_trans hre1 hr))
          (fun q hq p hp ho => hL q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
      · exact h1.rfit o axs hnew (fun q hq p hp ho => hL q (List.mem_append_left _ hq) p hp ho) x hx), (fun o hL x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h2.rnorm o (fun q hq p hp ho => hL q (List.mem_append_right _ hq) p (hsp' _ _ hp) ho) x hx
      · exact h1.rnorm o (fun q hq p hp ho => hL q (List.mem_append_left _ hq) p hp ho) x hx),
    OnceK.append h1.once h2.once (fun x hx => h1.prep.isSome hx) (fun x y r hx hy => by
      obtain ⟨p2, hp2, hd2⟩ := List.mem_filterMap.1 hx
      obtain ⟨p1, hp1, hd1⟩ := List.mem_filterMap.1 hy
      have a := h1.regs y p1 hp1 r (aliasDst_mem hd1)
      rcases (h2.dfs x p2 hp2 r hd2).2 with b | b
      · omega
      · simp only [regsOf, List.mem_flatMap] at b
        obtain ⟨e, he, hre⟩ := b
        have := hlt e (List.mem_append_right _ he) r hre
        rcases (h1.dfs y p1 hp1 r hd1).2 with c | c
        · omega
        · simp only [regsOf, List.mem_flatMap] at c
          obtain ⟨q, hq, hrq⟩ := c
          exact hap q hq e he r hrq hre),
    (fun o e he z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨q, hq, e'⟩ := h2.rsrc o _ (by rw [h1.soft, he]; rfl) z hz
        exact ⟨q, List.mem_append_left _ hq, e'⟩
      · obtain ⟨q, hq, e'⟩ := h1.rsrc o e he z hz
        exact ⟨q, List.mem_append_right _ hq, e'⟩)⟩
  rotate_right 1
  · intro x p hp d hd
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨a, b⟩ := h2.dfs x p hp d hd
      exact ⟨by rw [← h1.cond d]; exact a,
        b.elim (fun h => Or.inl (Nat.le_trans hre1 h)) (fun h => Or.inr (mem_regsOf_right h))⟩
    · obtain ⟨a, b⟩ := h1.dfs x p hp d hd
      exact ⟨a, b.imp id mem_regsOf_left⟩
  -- regs
  · intro x p hp r hr
    rcases List.mem_append.1 hp with hp | hp
    · exact h2.regs x p hp r hr
    · exact Nat.lt_of_lt_of_le (h1.regs x p hp r hr) hre2
  -- nil
  · intro x hx
    show K2 x ++ K1 x = []
    rw [h1.nil x (fun q hq => hx q (List.mem_append.2 (Or.inl hq))), h2.nil x (fun q hq => ?_)]
    · rfl
    obtain ⟨a, b⟩ := hx q (List.mem_append.2 (Or.inr hq))
    refine ⟨a, fun p hp => ?_⟩
    rw [hsp q hq] at hp
    obtain ⟨b1, b2⟩ := b p hp
    refine ⟨b1, fun c hc => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := h1.soft_some hc
    exact b2 c0 hc0
  -- sem
  · intro x hxs hxp
    have hxs1 : HoonMap.get s1.soft x = none := h1.soft_none hxs
    have hxp1 : HoonMap.get s1.sofp x = none := by
      rw [h1.sofp]; split
      · rfl
      · exact hxp
    have a2 : OpsSem N (fun _ => True) _ _ := @WkM.sem _ _ N s1 s2 L2 K2 H2 KB2 R2 h2 x hxs1 hxp1
    rw [hU1] at a2
    rw [List.map_append, List.filter_append]
    exact @OpsSem.append _ _ N _ _ _ _ _ (h1.sem x hxs hxp) a2
      (fun q hq e he => hap q (List.mem_filter.1 hq).1 e (List.mem_filter.1 he).1)
  -- imm
  · intro x hxs
    have a2 : ImmAt _ _ := @WkM.imm _ _ N s1 s2 L2 K2 H2 KB2 R2 h2 x (h1.soft_none hxs)
    rw [hU1] at a2
    rw [List.map_append]
    refine @ImmAt.append _ _ _ _ _ _ (h1.imm x hxs) a2 (fun p hp r hr q hq => ?_)
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    rw [poleRegs_renPole] at hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    have := hU r0 (h1.regs x p0 hp0 r0 hr0)
    have := (h2.hreg x q hq).1
    omega
  -- hreg
  · intro x q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨Nat.le_trans hre1 (h2.hreg x q hq).1, (h2.hreg x q hq).2⟩
    · exact ⟨(h1.hreg x q hq).1, Nat.lt_of_lt_of_le (h1.hreg x q hq).2 hre2⟩
  -- bond
  · intro o e he
    have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    have b2 := h2.bond o _ he1
    rw [hU1] at b2
    show (K2 o ++ K1 o).map _ = immOps (KB2 o ++ KB1 o)
    rw [List.map_append, b2, h1.bond o e he, immOps_append]
  -- kbh
  · intro o x q hq q' hq'
    rcases List.mem_append.1 hq with hq | hq <;> rcases List.mem_append.1 hq' with hq' | hq'
    · exact h2.kbh o x q hq q' hq'
    · have := (h1.hreg x q' hq').2
      have := (h1.hreg x q' hq').1
      rcases kb2 o q hq with h | h <;> omega
    · have := (h2.hreg x q' hq').1
      rcases kb1 o q hq with h | h <;> omega
    · exact h1.kbh o x q hq q' hq'
  -- sofp
  · intro l
    rw [h2.sofp, h1.sofp, List.map_append]
    by_cases a : l ∈ L1.map (·.o) <;> by_cases b : l ∈ L2.map (·.o) <;> simp [a, b]
  -- soft
  · intro o
    rw [h2.soft, h1.soft]
    cases HoonMap.get s.soft o with
    | none => rfl
    | some e => simp [List.append_assoc]
  -- rnil
  · intro o ho
    obtain ⟨r1, k1⟩ := h1.rnil o (fun q hq => ho q (List.mem_append.2 (Or.inl hq)))
    obtain ⟨r2, k2⟩ := h2.rnil o (fun q hq p hp => ho q (List.mem_append.2 (Or.inr hq)) p (hsp' _ _ hp))
    show R2 o ++ R1 o = [] ∧ KB2 o ++ KB1 o = []
    rw [r1, r2, k1, k2]
    exact ⟨rfl, rfl⟩
  -- rreg
  · intro o x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h2.rreg o x hx
    · exact ⟨Nat.lt_of_lt_of_le (h1.rreg o x hx).1 hre2,
        fun r hr => Nat.lt_of_lt_of_le ((h1.rreg o x hx).2 r hr) hre2⟩
  -- rh
  · intro o z hz r hr
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨a, b⟩ := h2.rh o z hz r hr
      refine ⟨?_, fun x q' hq' => ?_⟩
      · rcases a with ⟨a, q, hq, hrq⟩ | a
        · exact Or.inl ⟨a, q, List.mem_append_right _ hq, hrq⟩
        · exact Or.inr (by omega)
      rcases List.mem_append.1 hq' with hq' | hq'
      · exact b x q' hq'
      · have := (h1.hreg x q' hq').2
        have := (h1.hreg x q' hq').1
        rcases a with ⟨a, _⟩ | a <;> omega
    · obtain ⟨a, b⟩ := h1.rh o z hz r hr
      refine ⟨?_, fun x q' hq' => ?_⟩
      · rcases a with ⟨a, q, hq, hrq⟩ | a
        · exact Or.inl ⟨a, q, List.mem_append_left _ hq, hrq⟩
        · exact Or.inr (by omega)
      rcases List.mem_append.1 hq' with hq' | hq'
      · have := (h2.hreg x q' hq').1
        rcases a with ⟨a, _⟩ | a <;> omega
      · exact b x q' hq'
  -- cut
  · intro o e he
    have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    obtain ⟨G1, hG1, hkb1, hc1⟩ := h1.cut o e he
    obtain ⟨G2, hG2, hkb2, hc2⟩ := h2.cut o _ he1
    have hG2' : pend s L2 o = some G2 := by rw [← pend_congr hsp o]; exact hG2
    have hG : pend s (L1 ++ L2) o = some (G1 ++ G2) := by rw [pend_append, hG1, hG2']; rfl
    have hg1 : ∀ x, TReg G1 x → x < N := fun x hx => by
      obtain ⟨q, hq, hr⟩ := treg_pend hG1 hx; exact hlt1 q hq x hr
    have hg2 : ∀ x, TReg G2 x → x < N := fun x hx => by
      obtain ⟨q, hq, hr⟩ := treg_pend hG2' hx; exact hlt2 q hq x hr
    refine ⟨G1 ++ G2, hG, fun q hq => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · rcases hkb2 q hq with h | h
        · exact Or.inl (treg_append.2 (Or.inr h))
        · exact Or.inr ⟨Nat.le_trans hre1 h.1, h.2⟩
      · rcases hkb1 q hq with h | h
        · exact Or.inl (treg_append.2 (Or.inl h))
        · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 hre2⟩
    · obtain ⟨AR1, hAR1, ha1, cr1⟩ := hc1 a' (fun q hq => ha' q (List.mem_append.2 (Or.inr hq)))
      obtain ⟨AR2, hAR2, ha2, cr2⟩ := hc2 a' (fun q hq => ha' q (List.mem_append.2 (Or.inl hq)))
      rw [hU1] at hAR2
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

/-! ## 4.  The state after a walk, and the walk over a need -/

namespace WkM

variable {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole} {H KB : Nat → List (Nat × Noun)}
  {R : Nat → List Rec}

/-- A soft label of the state after a walk is one of the state before, and no label of the walk. -/
theorem sofp_some (w : WkM N s s' L K H KB R) {l : Nat} {p : SoftPart} (hl : HoonMap.get s'.sofp l = some p) :
    HoonMap.get s.sofp l = some p ∧ l ∉ L.map (·.o) := by
  rw [w.sofp] at hl
  split at hl
  · cases hl
  · exact ⟨hl, by assumption⟩

/-- `StOK` of the state that a walk of `+mede` leaves. -/
theorem ok (w : WkM N s s' L K H KB R) (hok : StOK s) (hK0 : NoPl s K) : StOK s' := by
  have h := StOK_prep hok w.prep w.regs hK0
  refine ⟨h.nodrop, h.lab, ?_, h.defs, ?_, h.uses, ?_, h.tagl,
    h.dom.mono (Nat.le_refl _) (fun x b' hb' => Or.inl ⟨b', hb', rfl, id⟩)
      (fun o c' hc' => by obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'; exact ⟨e0, he0, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun o ho => w.soft_none ho) (fun l sp hl => ⟨l, sp, (w.sofp_some hl).1, rfl⟩)
      (hok.dom.nodes.sub (fun l p hl => (w.sofp_some hl).1))
      (h.dom.shape.mono (s' := s') (fun o c' hc' => by
          obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'; exact ⟨e0, he0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun o c hc x _ b hx => ⟨b, hx, rfl, rfl⟩) (fun o c hc x _ hx => hx)
        (fun o c hc r hr hn => by rw [w.cond]; exact hn) (fun o c _ b hb => hb)
        (fun o c _ b' hb' p hp' => Or.inr ⟨b', hb', hp'⟩) (fun o c _ b hb => hb)
        (fun o c _ _ ep _ _ b hx hn => ⟨⟨[], hx⟩, hn⟩)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.zero⟩
  · obtain ⟨rank, h1, h2⟩ := h.acyc
    refine ⟨rank, h1, fun o e he hk => ?_⟩
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h2 o e0 he0 hk
  · intro k e hk
    rw [w.cond] at hk
    exact ⟨Nat.lt_of_lt_of_le (hok.cond k e hk).1 w.re_le, Nat.lt_of_lt_of_le (hok.cond k e hk).2 w.re_le⟩
  · intro l p hl
    have := hok.sofp l p (w.sofp_some hl).1
    rw [w.soft]
    cases hs : HoonMap.get s.soft p.o with
    | none => rw [hs] at this; cases this
    | some _ => rfl
  · intro o e he
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.key o e0 he0
  · intro o e he hk
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.out o e0 he0 hk
  · intro o e he
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.regs o e0 he0
  · intro o e he
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.pros o e0 he0
  · intro o e he x hx
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    rcases List.mem_append.1 hx with hx | hx
    · exact w.rreg o x hx
    · exact h.soft.req o e0 he0 x hx
  · intro l p hl
    exact h.soft.lab l p (w.sofp_some hl).1
  · intro o e he hk2 ep body ha
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.epi o e0 he0 hk2 ep body ha

/-- **No op of a walk of `+mede` goes in front of the `plain` block of an open call**, when no request
is at one: `plain` is no block of a bond (PLAIN-NB) and no head. -/
theorem noPl (w : WkM N s s' L K H KB R) (hok : StOK s)
    (hpl : ∀ q ∈ L, ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ q.o ∧ c.last ≠ q.o) : NoPl s K :=
  ⟨fun o c hc => ⟨w.nil _ (fun q hq => ⟨fun e => (hpl q hq o c hc).1 e.symm, fun p hp => by
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (hok.sofp q.o p hp)
    exact ⟨fun e => (by have := hok.dom.plainNB o c hc; rw [← e, hc'] at this; cases this),
      fun c2 hc2 => hok.plain_ne_head hc hc2⟩⟩), w.nil _ (fun q hq => ⟨fun e => (hpl q hq o c hc).2 e.symm, fun p hp => by
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (hok.sofp q.o p hp)
    exact ⟨fun e => (by have := hok.dom.lastNB o c hc; rw [← e, hc'] at this; cases this),
      fun c2 hc2 => hok.last_ne_head hc hc2⟩⟩)⟩, fun o c hc p hp => (by
    have h1 : renPole (unproxy s.g.cond) p ∈ immOps (KB o) := by
      rw [← w.bond o c hc]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    rw [← pureOp_ren (unproxy s.g.cond)]
    obtain ⟨q, _, hq⟩ := List.mem_map.1 h1
    rw [← hq]; rfl)⟩

/-- The `plain` blocks of the open calls are the same after a walk of `+mede`. -/
theorem plain_next (w : WkM N s s' L K H KB R) {x : Nat}
    (h : ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ x ∧ c.last ≠ x) :
    ∀ o c, HoonMap.get s'.soft o = some c → c.plain ≠ x ∧ c.last ≠ x := fun o c hc => by
  obtain ⟨e0, he0, rfl⟩ := w.soft_some hc
  exact h o e0 he0

/-- The open code of the state that a walk of `+mede` leaves. -/
theorem unpM (w : WkM N s s' L K H KB R) (o : Nat) :
    HoonMap.get (unpM s'.g) o = (HoonMap.get (unpM s.g) o).map fun b =>
      ⟨b.par, (K o).map (renPole (unproxy s.g.cond)) ++ b.body, b.fin⟩ := by
  rw [get_unpM, get_unpM, w.unp]
  have hb : HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ := w.prep.blocks o
  rw [hb]
  cases HoonMap.get s.g.blocks o with
  | none => rfl
  | some b => simp [renBlob]

/-- (DEFS) of a walk of `+mede`: an op put in front defines a new register or a register of a request, and so
does a record; no soft call changes its `pro`. -/
theorem defs (w : WkM N s s' L K H KB R) : Defs s s' (fun x => x ∈ regsOf L) := by
  refine Defs.ofU (Defs.prepB (fun o => (K o).map (renPole (unproxy s.g.cond))) w.unpM
    (fun o p hp d hd => ?_)) (fun o c' hc' hk x hx => ?_) (fun o c' hc' q hq x hx => ?_)
  · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    have e : Opt.aliasDst (renPole (unproxy s.g.cond) p0) = (Opt.aliasDst p0).map (unproxy s.g.cond) := by
      cases p0 <;> rfl
    rw [e] at hd
    cases hd0 : Opt.aliasDst p0 with
    | none => rw [hd0] at hd; cases hd
    | some d0 =>
      rw [hd0] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      obtain ⟨a, b⟩ := w.dfs o p0 hp0 d0 hd0
      have : unproxy s.g.cond d0 = d0 := by unfold unproxy; rw [a]
      rw [← hd, this]; exact b
  · rw [w.soft] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c =>
      rw [hc] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      exact Or.inr (Or.inr ⟨o, c, hc, hk, hx⟩)
  · rw [w.soft] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c =>
      rw [hc] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      rcases List.mem_append.1 hq with hq | hq
      · rcases (w.rh o q hq x hx).1 with ⟨_, q0, hq0, h⟩ | h
        · exact Or.inr (Or.inl (List.mem_flatMap.2 ⟨q0, hq0, h⟩))
        · exact Or.inl h.1
      · exact Or.inr (Or.inr ⟨o, c, hc, q, hq, hx⟩)

end WkM

/-- The walk over no request. -/
theorem WkM.none (N : Nat) (s : GenSf TM) :
    WkM N s s [] (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => []) := by
  refine ⟨Prep.refl s.g, fun _ => rfl, fun _ p hp => (by cases hp), fun _ _ => rfl, fun _ _ _ => OpsSem.nil N _,
    fun _ _ => ImmAt.nil _ rfl, fun _ q hq => (by cases hq), fun _ _ _ => rfl, fun _ _ q hq => (by cases hq),
    fun l => (by simp), fun o => (by cases HoonMap.get s.soft o <;> rfl), fun _ _ => ⟨rfl, rfl⟩,
    fun _ x hx => (by cases hx), fun _ x hx => (by cases hx), fun o e he => ⟨[], rfl, fun q hq => (by cases hq), fun a' _ =>
      ⟨[], rfl, fun y ⟨t, ht, _⟩ => (by cases ht), ?_⟩⟩, fun _ p hp => (by cases hp),
    fun _ _ _ x hx => (by cases hx), fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩,
    fun _ x hx => (by cases hx), fun _ q hq => (by cases hq), fun _ x hx => (by cases hx),
    fun _ _ => List.nodup_nil, fun _ x hx => (by cases hx), fun _ _ _ _ x hx => (by cases hx), fun _ _ x hx => (by cases hx),
    OnceK.nil s.g, fun _ _ _ z hz => (by cases hz)⟩
  rw [cutAll_nil]
  exact CutRel.nil_some _ ⟨[], []⟩

/-- After a walk of `+mede` over the first requests, the state is good for a walk over the rest. -/
theorem WalkPre.nextM {N : Nat} {s s1 : GenSf TM} {L1 L2 : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (h : WalkPre N s.g (L1 ++ L2))
    (w : WkM N s s1 L1 K H KB R) : WalkPre N s1.g L2 := by
  refine ⟨by rw [w.drop]; exact h.drop, Nat.le_trans h.re w.re_le, (nodup_regsOf_append h.nodup).2.1,
    fun r hr => h.lt r (mem_regsOf_right hr), ?_, ?_⟩
  · intro k e hk
    rw [w.cond] at hk
    exact Nat.lt_of_lt_of_le (h.ck k e hk) w.re_le
  · intro r hr
    rw [w.cond]
    exact h.nc r (mem_regsOf_right hr)

/-- **What the gate of `+mede` asks of the place of a request**: a block that is no soft label and no block of a
bond, or a soft label of an open call whose head is another block than the block of its bond and is no block of
a bond (the clause `lab` of `SoftDom`), with a need without a `%lax` part ((PIECE)). -/
def EntM (s : GenSf TM) (q : Req) : Prop :=
  (HoonMap.get s.sofp q.o = none ∧ HoonMap.get s.soft q.o = none) ∨
  ∃ sp c, HoonMap.get s.sofp q.o = some sp ∧ HoonMap.get s.soft sp.o = some c ∧ c.head ≠ sp.o ∧
    HoonMap.get s.soft c.head = none ∧ noLax q.sur.ned = true

/-- A walk over other places keeps it. -/
theorem EntM.next {N : Nat} {s s1 : GenSf TM} {L1 : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s1 L1 K H KB R) {q : Req} (h : EntM s q)
    (hq : q.o ∉ L1.map (·.o)) : EntM s1 q := by
  rcases h with ⟨h1, h2⟩ | ⟨sp, c, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨by rw [w.sofp, ite_eq_right hq]; exact h1, w.soft_none h2⟩
  · exact Or.inr ⟨sp, { c with req := R sp.o ++ c.req }, by rw [w.sofp, ite_eq_right hq]; exact h1,
      by rw [w.soft, h2]; rfl, h3, w.soft_none h4, h5⟩

/-- **The gate of `+mede` at one request**, at a block or at a soft label. -/
theorem wkM_gate {N : Nat} (k : Noun) {x : Nat} {su : Sure LS} {s s' : GenSf TM}
    (h : medeGateS k x su s = some ((), s')) (hok : StOK s) (hw : WalkPre N s.g [⟨x, su, k, whole⟩])
    (he : EntM s ⟨x, su, k, whole⟩) : ∃ K H KB R, WkM N s s' [⟨x, su, k, whole⟩] K H KB R := by
  have hr : ∀ r ∈ flattenNeed su.ned, r ∈ regsOf [(⟨x, su, k, whole⟩ : Req)] := fun r hr => by
    simpa [regsOf] using hr
  rcases he with ⟨h1, h2⟩ | ⟨sp, c, h1, h2, h3, h4, h5⟩
  · obtain ⟨K, w⟩ := wkM_block k h h1 h2 hw
    exact ⟨K, _, _, _, w⟩
  · exact wkM_label k h hok hw.re h1 h2 h3 h4 h5 (by have := hw.nodup; simpa [regsOf] using this)
      (fun r hr' => hw.lt r (hr r hr')) (fun r hr' => hw.nc r (hr r hr'))

/-- A gate, then a walk: the step of the walk over a need. -/
theorem wkM_cons {N : Nat} {s s1 s' : GenSf TM} {q : Req} {L2 : List Req} {K1 K2 : Nat → List Pole}
    {H1 H2 KB1 KB2 : Nat → List (Nat × Noun)} {R1 R2 : Nat → List Rec} (hok : StOK s)
    (hw : WalkPre N s.g ([q] ++ L2)) (hno : ∀ e ∈ L2, e.o ∉ [q].map (·.o)) (w1 : WkM N s s1 [q] K1 H1 KB1 R1)
    (w2 : WkM N s1 s' L2 K2 H2 KB2 R2) : ∃ K H KB R, WkM N s s' (q :: L2) K H KB R :=
  ⟨_, _, _, _, w1.append w2 hok hw.re hw.apart (fun e he r hr => hw.lt r (List.mem_flatMap.2 ⟨e, he, hr⟩)) hno⟩

/-- **The `roll` of `+walk-lazy` with the gate of `+mede`**, over entries at different places, each at a block
or at a soft label (`EntM`). -/
theorem walkEntsM {N : Nat} (k : Noun) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (medeGateS k) es s = some ((), s') → StOK s →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, k, whole⟩) →
    (∀ e ∈ es, EntM s ⟨e.o, e.sure, k, whole⟩) → (es.map (·.o)).Nodup →
    (∀ e ∈ es, ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ e.o ∧ c.last ≠ e.o) →
    ∃ K H KB R, WkM N s s' (es.map fun e => ⟨e.o, e.sure, k, whole⟩) K H KB R
  | [], s, s', h, _, _, _, _, _ => by
    simp only [walkEntsS] at h
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨_, _, _, _, WkM.none N s⟩
  | e :: rest, s, s', h, hok, hw, hE, hnd, hpl => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bind_some h
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, k, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, k, whole⟩) := hw
    obtain ⟨K1, H1, KB1, R1, w1⟩ := wkM_gate k h1 hok hw'.left (hE e List.mem_cons_self)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hno : ∀ q ∈ rest.map (fun e => (⟨e.o, e.sure, k, whole⟩ : Req)),
        q.o ∉ [(⟨e.o, e.sure, k, whole⟩ : Req)].map (·.o) := by
      intro q hq hm
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
      exact hnd.1 (by rw [← hm]; exact List.mem_map_of_mem he')
    obtain ⟨K2, H2, KB2, R2, w2⟩ := walkEntsM k rest s1 s' h2
      (w1.ok hok (w1.noPl hok (fun q hq => by cases List.mem_singleton.1 hq; exact hpl e List.mem_cons_self)))
      (hw'.nextM w1)
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1 (hno _ (List.mem_map_of_mem he'))) hnd.2
      (fun e' he' => w1.plain_next (hpl e' (List.mem_cons_of_mem _ he')))
    exact wkM_cons hok hw' hno w1 w2

/-- **`+walk-lazy` with the gate of `+mede`** over a need: the request of the sure part at the block `o`, then
the entries, at different places, each at a block or at a soft label. -/
theorem walkM {N : Nat} (k : Noun) (o : Nat) (l : Lazy LS) (s s' : GenSf TM)
    (h : walkLazyS (medeGateS k) o l s = some ((), s')) (hok : StOK s) (hw : WalkPre N s.g (about k o l whole))
    (hE : ∀ q ∈ about k o l whole, EntM s q) (hnd : ((about k o l whole).map (·.o)).Nodup)
    (hpl : ∀ q ∈ about k o l whole, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ q.o ∧ c.last ≠ q.o) :
    ∃ K H KB R, WkM N s s' (about k o l whole) K H KB R := by
  unfold walkLazyS at h
  obtain ⟨u1, s1, h1, h2⟩ := bind_some h
  have hw' : WalkPre N s.g ([(⟨o, l.sure, k, whole⟩ : Req)] ++ l.ents.map fun e => ⟨e.o, e.sure, k, whole⟩) := hw
  obtain ⟨K1, H1, KB1, R1, w1⟩ := wkM_gate k h1 hok hw'.left (hE _ List.mem_cons_self)
  have hnd' : (o :: (l.ents.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)).map (·.o)).Nodup := hnd
  rw [List.nodup_cons] at hnd'
  have hno : ∀ q ∈ l.ents.map (fun e => (⟨e.o, e.sure, k, whole⟩ : Req)),
      q.o ∉ [(⟨o, l.sure, k, whole⟩ : Req)].map (·.o) := by
    intro q hq hm
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
    exact hnd'.1 (by rw [← hm]; exact List.mem_map_of_mem hq)
  obtain ⟨K2, H2, KB2, R2, w2⟩ := walkEntsM k l.ents s1 s' h2
    (w1.ok hok (w1.noPl hok (fun q hq => by cases List.mem_singleton.1 hq; exact hpl _ List.mem_cons_self)))
    (hw'.nextM w1)
    (fun e' he' => (hE _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he'))).next w1
      (hno _ (List.mem_map_of_mem he'))) (by
      have := hnd'.2
      rwa [List.map_map] at this)
    (fun e' he' => w1.plain_next (hpl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he'))))
  exact wkM_cons hok hw' hno w1 w2

/-- A register of the requests at the labels of the call `o`: the request, its label and the part. -/
theorem treg_pend_lab {s : GenSf TM} {L : List Req} {o : Nat} {G : List Taken} (h : pend s L o = some G) {x : Nat}
    (hx : TReg G x) : ∃ q ∈ L, ∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = o ∧ x ∈ flattenNeed q.sur.ned := by
  obtain ⟨t, ht, hx⟩ := hx
  unfold pend at h
  obtain ⟨q, hq, hf⟩ := mapM_mem h t ht
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  unfold atBond at hq2
  unfold takePend at hf
  cases hp : HoonMap.get s.sofp q.o with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rw [hp] at hf hq2
    simp only [Option.bind_some] at hf
    split at hf
    · cases hf
      exact ⟨q, hq1, p, hp, by simpa using hq2, hx⟩
    · cases hf

/-- **(BOND-POS) IS KEPT BY THE WALK OF `+mede`** (the gate at the entries at soft labels,
with `+crash-need`): from `StOK`, (LAB-REQ), and the clauses of the entries of the walk against the needs of
their callees (`EntQ`, `ShQ`, which the class of the round gives).  The walk puts the immediates of the known leaves
in front of the block of the bond (`WkM.bond`): each is into a new register or into a register of an entry at a label
of the call (`WkM.cut`), which stands at the node of that label ((ENT-REG)); the labels of the walk are retired, the
other labels and the old records are apart from it ((NODES), (LAB-REQ)); and a record that the walk makes holds every
register below its node ((REQ-SHAPE), `WkM.rsh`) and none of an immediate (`WkM.kbr`: a need names a register once). -/
theorem WkM.bondPos {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (W : WkM N s s' L K H KB R) (hB : BondPos s)
    (al : BAlg) (hok : StOK s) (hR : ReqN s) (hsh : ∀ q ∈ L, ShQ s q) : BondPos s' := by
  have hE : ∀ q ∈ L, EntQ s q := fun q hq p hp c hc => (hsh q hq p hp c hc).1
  have old : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c' = { c with req := R o ++ c.req } := by
    intro o c' hc'
    rw [W.soft o] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c => rw [hc] at hc'; cases hc'; exact ⟨c, rfl, rfl⟩
  have hspo : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p ∧ l ∉ L.map (·.o) := by
    intro l p hl
    rw [W.sofp l] at hl
    by_cases hm : l ∈ L.map (·.o)
    · rw [ite_eq_left hm] at hl; cases hl
    · rw [ite_eq_right hm] at hl; exact ⟨hl, hm⟩
  refine hB.step al ?_ (fun l' p' hl' => ⟨l', p', (hspo l' p' hl').1, rfl, al.subRefl _⟩) ?_
  · intro o c' hc'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    refine ⟨c, hc, rfl, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, _, p, hp, hpo, hs⟩ := W.rsb o q hq
      refine Or.inr ⟨q0.o, p, hp, hpo, ?_⟩
      rcases hs with e | e | h'
      · exact Or.inl e
      · rw [e]; exact al.subRefl _
      · exact Or.inr h'
    · exact Or.inl hq
  · intro o c' hc' b' hb'
    obtain ⟨c, hc, rfl⟩ := old o c' hc'
    rw [W.unpM o] at hb'
    cases hb : HoonMap.get (Raw.unpM s.g) o with
    | none => rw [hb] at hb'; cases hb'
    | some b =>
      rw [hb] at hb'
      cases hb'
      refine ⟨b, _, rfl, rfl, fun op hop y hy => ?_⟩
      rw [W.bond o c hc] at hop
      obtain ⟨q, hq, rfl⟩ := mem_immOps hop
      have hyq : y = q.1 := by simpa [Opt.poleRegs] using hy
      subst hyq
      have hnd := (hok.dom.shape o c hc).nodup
      obtain ⟨G, hG, hkb, _⟩ := W.cut o c hc
      have hfree : q.1 ∉ flattenNeed c.ned →
          (∀ z ∈ R o ++ c.req, z.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 z.2.2.1 q.1) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node q.1 :=
        fun hno => ⟨fun _ _ _ => al.nmem _ _ _ _ hno, fun _ _ _ _ _ => al.nmem _ _ _ _ hno⟩
      rcases hkb q hq with ht | hnew
      · obtain ⟨e, he, p, hp, hpo, hye⟩ := treg_pend_lab hG ht
        subst hpo
        have hEnt := hE e he p hp c hc
        rcases hEnt.regs _ hye with hr | hno
        · refine ⟨fun z hz hz0 hbel => ?_, fun l p' hl hpo' hp0 => ?_⟩
          · rcases List.mem_append.1 hz with hz | hz
            · -- a record of the walk
              rcases W.rpr p.o z hz with h0 | hpre | ⟨e3, he3, p3, hp3, hpo3, hpre3, hn3, hu3⟩
              · exact hz0 h0
              · have hS := (W.rsh p.o c.ned (fun q' hq' p' hp' ho' =>
                  ⟨(hE q' hq' p' hp' c (by rw [ho']; exact hc)).shape,
                    (hsh q' hq' p' hp' c (by rw [ho']; exact hc)).2⟩) z hz).1
                exact W.kbr p.o q hq z hz (al.below _ _ _ _ _ hz0 hpre hS hbel)
              · by_cases hl : e3.o = e.o
                · rw [hl, hp] at hp3
                  cases hp3
                  have hP := hEnt.path
                  rw [hpre3] at hP
                  exact al.nmem _ _ _ _ (hP.zero_off _ hye) hbel
                · have hap : NApart p3.node p.node := hok.dom.nodes e3.o e.o p3 p hp3 hp hl hpo3
                  exact al.apart _ _ _ _ hnd hr hz0 (al.sub _ _ _ hap (Or.inr ⟨hn3, hu3⟩)).symm hbel
            · exact al.apart _ _ _ _ hnd hr hz0 (hR.2 e.o p hp c hc z hz) hbel
          · obtain ⟨hl', hnm⟩ := hspo l p' hl
            have hne : e.o ≠ l := fun e' => hnm (List.mem_map.2 ⟨e, he, e'⟩)
            exact al.apart _ _ _ _ hnd hr hp0 (hok.dom.nodes e.o l p p' hp hl' hne hpo'.symm)
        · exact hfree hno
      · exact hfree (fun hm => by have := (hok.soft.regs o c hc).1 _ hm; omega)

/-- **(REC-W) is kept by the walk of `+mede`**: the registers of its records at a call are distinct (`WkM.rdis`), and
each is new or a register of a request of the walk (`WkM.rh`), which nothing of the state before wrote ((ONCE), `hN`);
in front of the block of a bond it puts the immediates `KB o` alone (`WkM.bond`), each into a register that is new or
pending at the call (`WkM.cut`), so written by nothing before, and into no register of a record of the walk
(`WkM.kbr`). -/
theorem WkM.recW {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (W : WkM N s s' L K H KB R) (hok : StOK s)
    (hnd : (regsOf L).Nodup) (hN : ∀ r ∈ regsOf L, NoDef s r) (hW : RecW s) : RecW s' := by
  refine hW.stepN (fun o c' hc' => ?_)
  obtain ⟨c, hc, rfl⟩ := W.soft_some hc'
  refine ⟨c, R o, hc, rfl, W.rdis hnd o, fun q hq r hr => ?_, fun b' hb' => ?_⟩
  · rcases (W.rh o q hq r hr).1 with ⟨_, q0, hq0, hr0⟩ | h
    · exact hN r (List.mem_flatMap.2 ⟨q0, hq0, hr0⟩)
    · exact NoDef.of_ge hok h.1
  · rw [W.unpM o] at hb'
    cases hb0 : HoonMap.get (Raw.unpM s.g) o with
    | none => rw [hb0] at hb'; cases hb'
    | some b =>
      rw [hb0] at hb'
      cases hb'
      refine ⟨b, (K o).map (renPole (unproxy s.g.cond)), rfl, rfl, fun d hd => ?_⟩
      rw [W.bond o c hc] at hd
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      obtain ⟨q, hq, rfl⟩ := mem_immOps hp
      have e : d = q.1 := by simpa [Opt.aliasDst] using hpd.symm
      subst e
      refine ⟨?_, fun z hz hm => W.kbr o q hq z hz hm⟩
      obtain ⟨G, hG, hkb, _⟩ := W.cut o c hc
      rcases hkb q hq with h | h
      · obtain ⟨e0, he0, hr0⟩ := treg_pend hG h
        exact hN _ (List.mem_flatMap.2 ⟨e0, he0, hr0⟩)
      · exact NoDef.of_ge hok h.1

/-- The walk opens no call and keeps `last` and `plain` of every call ((OWN)) frame carries (REC-W), for requests at
distinct registers that nothing wrote ((ONCE)). -/
theorem WkM.ownAll {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) (hsh : ∀ q ∈ L, ShQ s q)
    (hok : StOK s) (hnd : (regsOf L).Nodup) (hNd : ∀ r ∈ regsOf L, NoDef s r)
    (hnm : ∀ q ∈ L, NormT q.sur.ned) : OwnAll s s' := by
  have hNo : NodesOK s.sofp := hok.dom.nodes
  refine ⟨fun x c' hc' => ?_, fun h => h.walk w.sofp w.soft hNo (fun o => ⟨(w.rnd hNo o).1, fun m hm =>
    (w.rnd hNo o).2 m (fun q hq p hp ho => hm q.o (List.mem_map.2 ⟨q, hq, rfl⟩) p hp ho)⟩),
    BK.mk (fun al hR hB => w.bondPos hB al hok hR hsh) (w.recW hok hnd hNd)⟩
  obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'
  refine ⟨x, e0, he0, rfl, rfl, rfl, fun q hq => ?_, rfl, rfl⟩
  rcases List.mem_append.1 hq with hq | hq
  · have hR := w.rsh x e0.ned (fun q0 hq0 p hp ho => (hsh q0 hq0).sh p hp e0 (by rw [ho]; exact he0)) q hq
    exact Or.inr ⟨⟨hR.1, hR.2, w.rpre x q hq, fun axs hax =>
      w.rfit x axs (axs_new hok he0 hax) (fun q0 hq0 p hp ho =>
        (hsh q0 hq0).fits hok (regsOf_nodup_mem hnd q0 hq0) hp (c := e0) (by rw [ho]; exact he0) hax) q hq⟩,
      w.rnorm x (fun q0 hq0 p hp ho =>
        ⟨((hsh q0 hq0).sh p hp e0 (by rw [ho]; exact he0)).2, hnm q0 hq0⟩) q hq⟩
  · exact Or.inl hq

/-! ## 5.  The pass of (HOME): the walk of `+mede` as a step of the families -/

theorem poleRegs_immOps {L : List (Nat × Noun)} {p : Pole} (hp : p ∈ immOps L) {x : Nat}
    (hx : x ∈ Opt.poleRegs p) : ∃ q ∈ L, x = q.1 := by
  obtain ⟨q, hq, rfl⟩ := mem_immOps hp
  exact ⟨q, hq, by simpa [Opt.poleRegs] using hx⟩

theorem famOp_immOps {L : List (Nat × Noun)} {p : Pole} (hp : p ∈ immOps L) {x : Nat}
    (hx : x ∈ famOp p) : ∃ q ∈ L, x = q.1 := by
  obtain ⟨q, hq, rfl⟩ := mem_immOps hp
  exact ⟨q, hq, by simpa [famOp, Opt.aliasDst] using hx⟩

set_option maxHeartbeats 1600000 in
/-- **(FAM-HOME) across the gate of `+mede` at an entry at a soft label**, from what the gate leaves (`GateS`):
the immediates `KB` in front of the block of the bond are into registers of the entry's need, which are in the
family of the call ((PEND-FAM)), or into new registers, which join it; the immediates `KH` in front of the head
of the call are into new registers, in no family; the records are of sources of `KH` and of needs of registers
of the entry's need or of new registers that nothing names.  Three steps: the block of the bond (`FamHome.bond`),
the head (`FamHome.prep`), the records (`FamHome.recordsN`). -/
theorem FamHome.atMedeLabel {cal : List Nat} {sur : NeedOrd} {kk : Sock} {T : Taken} {o : Nat} {sp : SoftPart}
    {c : SoftCall} {s s' : GenSf TM} {KB KH : List (Nat × Noun)} {R : List Rec} {ned : Need}
    (G : GateS cal sur kk T o sp c s s' KB KH R (fun x => x ∈ flattenNeed ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)))
    (h : FamHome s) (hok : StOK s) (hc : HoonMap.get s.soft sp.o = some c)
    (hne : c.head ≠ sp.o) (hhs : HoonMap.get s.soft c.head = none)
    (hNc : ∀ x ∈ flattenNeed ned, HoonMap.get s.g.cond x = none)
    (hNf : ∀ x ∈ flattenNeed ned, Fam s sp.o c x) :
    FamHome s' ∧ FamFr s s' := by
  have hre : s.g.re ≤ s'.g.re := G.prep.re_le
  have hrest := G.prep.rest
  have hcond : s'.g.cond = s.g.cond := by rw [hrest]
  have hKHn : ∀ q ∈ KH, HoonMap.get s.g.cond q.1 = none := fun q hq => cond_none_of_ge hok (G.kh q hq).1
  obtain ⟨bh, hbh, _⟩ := (hok.dom.shape sp.o c hc).head
  have hblk : ∀ y, HoonMap.get s'.g.blocks y = (HoonMap.get s.g.blocks y).map fun b =>
      ⟨b.par, (if y = sp.o then immOps KB else if y = c.head then immOps KH else []) ++ b.body, b.fin⟩ :=
    G.prep.blocks
  have hKB : ∀ p ∈ immOps KB, ∀ x ∈ Opt.poleRegs p,
      HoonMap.get s.g.cond x = none ∧ x < s'.g.re ∧ (Fam s sp.o c x ∨ s.g.re ≤ x) := by
    intro p hp x hx
    obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp hx
    rcases G.kb q hq with h1 | h1
    · exact ⟨hNc _ h1, Nat.lt_of_lt_of_le (Fam.lt hok hc (hNf _ h1)) hre, Or.inl (hNf _ h1)⟩
    · exact ⟨cond_none_of_ge hok h1.1, h1.2, Or.inr h1.1⟩
  -- the state with the immediates in front of the block of the bond alone
  obtain ⟨gb, hgb⟩ : ∃ gb : Gen TM, gb = { s'.g with blocks := HoonMap.put s'.g.blocks c.head bh } := ⟨_, rfl⟩
  have hgbb : gb.blocks = HoonMap.put s'.g.blocks c.head bh := by rw [hgb]
  have hgbr : gb.re = s'.g.re := by rw [hgb]
  have hgbc : gb.cond = s.g.cond := by rw [hgb]; exact hcond
  have Pb : Prep (fun y => if y = sp.o then immOps KB else []) s.g gb := by
    refine ⟨fun y => ?_, ?_, by rw [hgbr]; exact hre⟩
    · show HoonMap.get gb.blocks y = (HoonMap.get s.g.blocks y).map fun b =>
        ⟨b.par, (if y = sp.o then immOps KB else []) ++ b.body, b.fin⟩
      rw [hgbb, HoonMap.get_put]
      by_cases hy : y = c.head
      · subst hy
        rw [ite_eq_left rfl, hbh]
        simp [hne]
      · rw [ite_eq_right hy, hblk y]
        by_cases hy2 : y = sp.o
        · simp only [ite_eq_left hy2]
        · simp only [ite_eq_right hy2, ite_eq_right hy]
    · rw [hgb]
      exact congrArg (fun g : Gen TM => ({ g with blocks := HoonMap.put s'.g.blocks c.head bh } : Gen TM)) hrest
  have Ph : Prep (fun y => if y = c.head then immOps KH else []) gb s'.g := by
    refine ⟨fun y => ?_, by rw [hgb], by rw [hgbr]; exact Nat.le_refl _⟩
    show HoonMap.get s'.g.blocks y = (HoonMap.get gb.blocks y).map fun b =>
      ⟨b.par, (if y = c.head then immOps KH else []) ++ b.body, b.fin⟩
    rw [hgbb, HoonMap.get_put]
    by_cases hy : y = c.head
    · subst hy
      rw [ite_eq_left rfl, hblk c.head, hbh]
      simp [hne]
    · rw [ite_eq_right hy]
      simp only [ite_eq_right hy]
      cases HoonMap.get s'.g.blocks y <;> rfl
  have okb : StOK (⟨gb, s.soft, s.sofp⟩ : GenSf TM) := StOK_prep hok Pb
    (fun y p hp x hx => by
      have hp' : p ∈ (if y = sp.o then immOps KB else []) := hp
      by_cases hy : y = sp.o
      · rw [ite_eq_left hy] at hp'; rw [hgbr]; exact (hKB p hp' x hx).2.1
      · rw [ite_eq_right hy] at hp'; cases hp')
    ⟨fun o' c' hc' => by
        show (if c'.plain = sp.o then immOps KB else []) = [] ∧ (if c'.last = sp.o then immOps KB else []) = []
        rw [ite_eq_right (fun e => by have := hok.dom.plainNB o' c' hc'; rw [e, hc] at this; cases this),
          ite_eq_right (fun e => by have := hok.dom.lastNB o' c' hc'; rw [e, hc] at this; cases this)]
        exact ⟨rfl, rfl⟩,
      fun o' c' hc' p hp => by
        have hp' : p ∈ (if o' = sp.o then immOps KB else []) := hp
        by_cases hy : o' = sp.o
        · rw [ite_eq_left hy] at hp'
          obtain ⟨q, _, rfl⟩ := mem_immOps hp'
          rfl
        · rw [ite_eq_right hy] at hp'; cases hp'⟩
  have Ub : ∀ y, HoonMap.get (unpM gb) y = (HoonMap.get (unpM s.g) y).map fun b =>
      ⟨b.par, (if y = sp.o then immOps KB else []) ++ b.body, b.fin⟩ :=
    unpM_prep Pb (fun y p hp x hx => by
      have hp' : p ∈ (if y = sp.o then immOps KB else []) := hp
      by_cases hy : y = sp.o
      · rw [ite_eq_left hy] at hp'; exact (hKB p hp' x hx).1
      · rw [ite_eq_right hy] at hp'; cases hp')
  have Uh : ∀ y, HoonMap.get (unpM s'.g) y = (HoonMap.get (unpM gb) y).map fun b =>
      ⟨b.par, (if y = c.head then immOps KH else []) ++ b.body, b.fin⟩ :=
    unpM_prep Ph (fun y p hp x hx => by
      have hp' : p ∈ (if y = c.head then immOps KH else []) := hp
      by_cases hy : y = c.head
      · rw [ite_eq_left hy] at hp'
        obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp' hx
        rw [hgbc]; exact hKHn q hq
      · rw [ite_eq_right hy] at hp'; cases hp')
  -- the block of the bond
  obtain ⟨hHb, fb, kb⟩ := h.bond (sb := ⟨gb, s.soft, s.sofp⟩) hok rfl hc (K := immOps KB)
    (fun y hy => by
      show HoonMap.get (unpM gb) y = _
      rw [Ub y]
      simp only [ite_eq_right hy]
      cases HoonMap.get (unpM s.g) y <;> rfl)
    (by
      show HoonMap.get (unpM gb) sp.o = _
      rw [Ub sp.o, ite_eq_left rfl])
    (fun p hp x hx => (hKB p hp x hx).2.2.elim Or.inr (fun h1 => Or.inl (NoFam.of_ge hok h1)))
    (fun p hp x hx => by
      obtain ⟨q, hq, rfl⟩ := famOp_immOps hp hx
      rcases G.kb q hq with h1 | h1
      · exact Or.inl (hNf _ h1)
      · refine Or.inr ⟨h1.1, ?_, fun k d hk => ?_⟩
        · show HoonMap.get gb.cond q.1 = none
          rw [hgbc]; exact cond_none_of_ge hok h1.1
        · have hk' : HoonMap.get gb.cond k = some d := hk
          rw [hgbc] at hk'
          have := (hok.cond k d hk').2
          omega)
    (fun k e hk => Or.inl (by
      have hk' : HoonMap.get gb.cond k = some e := hk
      rw [hgbc] at hk'; exact hk'))
    (fun r _ => by show unproxy gb.cond r = _; rw [hgbc])
  -- the head of the call
  have hKHnf : ∀ q ∈ KH, NoFam (⟨gb, s.soft, s.sofp⟩ : GenSf TM) q.1 := fun q hq o' c' hc' hf => by
    rcases kb o' c' q.1 hc' hf with ⟨c0, hc0, hf0⟩ | ⟨_, _, p, hp, hx⟩
    · have := Fam.lt hok hc0 hf0
      have := (G.kh q hq).1
      omega
    · obtain ⟨q0, hq0, e⟩ := famOp_immOps hp hx
      have := G.kbkh q0 hq0 q hq
      omega
  obtain ⟨hH1, f1⟩ := hHb.prep (sb := ⟨s'.g, s.soft, s.sofp⟩) okb rfl
    (by show s'.g.cond = gb.cond; rw [hgbc, hcond])
    (K := fun y => if y = c.head then immOps KH else []) Uh
    (fun y p hp x hx => by
      have hp' : p ∈ (if y = c.head then immOps KH else []) := hp
      by_cases hy : y = c.head
      · rw [ite_eq_left hy] at hp'
        obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp' hx
        exact hKHnf q hq
      · rw [ite_eq_right hy] at hp'; cases hp')
    (fun o' c' hc' => by
      have hc'' : HoonMap.get s.soft o' = some c' := hc'
      show (if o' = c.head then immOps KH else []) = []
      rw [ite_eq_right (fun e => by rw [e, hhs] at hc''; cases hc'')])
  have ok1 : StOK (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) := StOK_prep okb Ph
    (fun y p hp x hx => by
      have hp' : p ∈ (if y = c.head then immOps KH else []) := hp
      by_cases hy : y = c.head
      · rw [ite_eq_left hy] at hp'
        obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp' hx
        exact (G.kh q hq).2
      · rw [ite_eq_right hy] at hp'; cases hp')
    ⟨fun o' c' hc' => by
        have hc'' : HoonMap.get s.soft o' = some c' := hc'
        show (if c'.plain = c.head then immOps KH else []) = [] ∧ (if c'.last = c.head then immOps KH else []) = []
        rw [ite_eq_right (fun e => hok.plain_ne_head hc'' hc e.symm), ite_eq_right (fun e => hok.last_ne_head hc'' hc e.symm)]
        exact ⟨rfl, rfl⟩,
      fun o' c' hc' p hp => by
        have hc'' : HoonMap.get s.soft o' = some c' := hc'
        have hp' : p ∈ (if o' = c.head then immOps KH else []) := hp
        by_cases hy : o' = c.head
        · rw [hy, hhs] at hc''; cases hc''
        · rw [ite_eq_right hy] at hp'; cases hp'⟩
  -- the records
  have hsrcU : ∀ z ∈ R, unproxy s'.g.cond z.1 = z.1 ∧ ∃ q ∈ KH, q.1 = z.1 := fun z hz => by
    obtain ⟨⟨q, hq, e⟩, _⟩ := G.recs z hz
    exact ⟨by rw [hcond, ← e]; exact unproxy_fix (hKHn q hq), q, hq, e⟩
  have hgrow1 : ∀ x, Fam s sp.o c x → Fam (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) sp.o c x := fun x hf => by
    obtain ⟨c1, hc1, hf1⟩ := fb.grow sp.o c x hc hf
    obtain ⟨c2, hc2, hf2⟩ := f1.grow sp.o c1 x hc1 hf1
    have e : HoonMap.get s.soft sp.o = some c2 := hc2
    rw [hc] at e; cases e; exact hf2
  have hUn : ∀ z ∈ R, ∀ x ∈ flattenNeed z.2.1,
      Fam s sp.o c x ∨ Unused (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) x := by
    intro z hz x hxz
    rcases (G.recs z hz).2 x hxz with h1 | h1
    · exact Or.inl (hNf x h1)
    · have U0 := Unused.of_ge hok h1.1
      refine Or.inr ⟨fun y b hb hx => ?_, by show HoonMap.get s'.g.cond x = none; rw [hcond]; exact U0.nprox,
        fun k e hk => U0.ndef k e (by rw [← hcond]; exact hk), fun y e' he' => by
          obtain ⟨a, b, d⟩ := U0.call y e' he'
          refine ⟨a, b, fun q hq => ?_⟩
          show unproxy s'.g.cond q.1 ≠ x ∧ _
          rw [hcond]; exact d q hq, fun y b hb hx => by
          have hb' : HoonMap.get (unpM s'.g) y = some b := hb
          rw [Uh y, Ub y] at hb'
          cases hb0 : HoonMap.get (unpM s.g) y with
          | none => rw [hb0] at hb'; cases hb'
          | some b0 =>
            rw [hb0] at hb'
            simp only [Option.map_some, Option.some.injEq] at hb'
            subst hb'
            exact U0.par y b0 hb0 hx⟩
      have hb' : HoonMap.get (unpM s'.g) y = some b := hb
      rw [Uh y, Ub y] at hb'
      cases hb0 : HoonMap.get (unpM s.g) y with
      | none => rw [hb0] at hb'; cases hb'
      | some b0 =>
        rw [hb0] at hb'
        simp only [Option.map_some, Option.some.injEq] at hb'
        subst hb'
        simp only [List.flatMap_append, List.mem_append] at hx
        rcases hx with (hx | hx | hx) | hx
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
          by_cases hy : y = c.head
          · rw [ite_eq_left hy] at hp
            obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp hxp
            have := G.rkh z hz _ hxz q hq
            omega
          · rw [ite_eq_right hy] at hp; cases hp
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
          by_cases hy : y = sp.o
          · rw [ite_eq_left hy] at hp
            obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp hxp
            exact G.apart q hq z hz hxz
          · rw [ite_eq_right hy] at hp; cases hp
        · exact U0.blk y b0 hb0 (List.mem_append_left _ hx)
        · exact U0.blk y b0 hb0 (List.mem_append_right _ hx)
  have hsoft1 : HoonMap.get s'.soft sp.o = some { c with req := R ++ c.req } := by rw [G.soft, ite_eq_left rfl]
  obtain ⟨hH', gr, kp⟩ := FamHome.recordsN (sa := ⟨s'.g, s.soft, s.sofp⟩) (po := sp.o) (c := c) hc R s' hH1
    (BondApart.of_ok ok1) rfl hsoft1 (fun o' ho' => by rw [G.soft, ite_eq_right ho'])
    (fun z hz => by
      obtain ⟨hu, q, hq, e⟩ := hsrcU z hz
      show NoFam _ (unproxy s'.g.cond z.1)
      rw [hu, ← e]
      exact f1.noFam (hKHnf q hq) (by show q.1 < gb.re; rw [hgbr]; exact (G.kh q hq).2))
    (fun z hz z' hz' x hx => by
      obtain ⟨hu, q, hq, e⟩ := hsrcU z hz
      show unproxy s'.g.cond z.1 ≠ x
      rw [hu, ← e]
      have := G.rkh z' hz' x hx q hq
      omega)
    (fun z hz x hx => (hUn z hz x hx).imp (hgrow1 x) id)
  refine ⟨hH', ⟨fun o' c' x hc' hf hx => ?_, fun o' c0 x hc0 hf => ?_⟩⟩
  · rcases kp o' c' x hc' hf with ⟨e, he, hfe⟩ | ⟨ho', z, hz, hxz⟩
    · obtain ⟨e1, he1, hf1⟩ := f1.old o' e x he hfe (by show x < gb.re; rw [hgbr]; omega)
      exact fb.old o' e1 x he1 hf1 hx
    · rcases (G.recs z hz).2 x hxz with h1 | h1
      · rw [ho']; exact ⟨c, hc, hNf x h1⟩
      · omega
  · obtain ⟨c1, hc1, hf1⟩ := fb.grow o' c0 x hc0 hf
    obtain ⟨c2, hc2, hf2⟩ := f1.grow o' c1 x hc1 hf1
    exact gr o' c2 x hc2 hf2

/-- What the walk of `+mede` over the entries asks of them for (FAM-HOME): an entry at a block is at a block of
the state that is a home block of no open call, and its need is of registers in no family ((GOAL-FREE)); the
need of an entry at a soft label is of registers of the family of the call of the label ((PEND-FAM)). -/
structure MedeFamPre (s : GenSf TM) (es : List (LazyEnt LS)) : Prop where
  blk : ∀ e ∈ es, HoonMap.get s.sofp e.o = none → e.o < s.g.bo ∧
    (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) ∧ ∀ y ∈ flattenNeed e.sure.ned, NoFam s y
  lab : ∀ e ∈ es, ∀ sp, HoonMap.get s.sofp e.o = some sp → ∀ y ∈ flattenNeed e.sure.ned,
    ∃ c, HoonMap.get s.soft sp.o = some c ∧ Fam s sp.o c y

/-- **(FAM-HOME) across the walk of `+mede`** over entries at blocks (`medeGate_leaf`) and at soft labels
(`FamHome.atMedeLabel`). -/
theorem FamHome.atMedeWalkS {N : Nat} (k : Noun) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    FamHome s → StOK s → walkEntsS (medeGateS k) es s = some ((), s') →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, k, whole⟩) →
    (∀ e ∈ es, EntM s ⟨e.o, e.sure, k, whole⟩) → (es.map (·.o)).Nodup →
    (∀ e ∈ es, ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ e.o ∧ c.last ≠ e.o) →
    MedeFamPre s es → FamHome s' ∧ FamFr s s'
  | [], s, s', h, _, hwk, _, _, _, _, _ => by
    simp only [walkEntsS] at hwk
    have h' : some ((), s) = some ((), s') := hwk
    cases h'
    exact ⟨h, FamFr.refl s⟩
  | e :: rest, s, s', h, hok, hwk, hw, hE, hnd, hpl, pre => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, k, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, k, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨K1, H1, KB1, R1, w1⟩ := wkM_gate k h1 hok hw'.left (hE e hme)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hno : ∀ q ∈ rest.map (fun e => (⟨e.o, e.sure, k, whole⟩ : Req)),
        q.o ∉ [(⟨e.o, e.sure, k, whole⟩ : Req)].map (·.o) := by
      intro q hq hm
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
      exact hnd.1 (by rw [← hm]; exact List.mem_map_of_mem he')
    have ok1 : StOK s1 :=
      w1.ok hok (w1.noPl hok (fun q hq => by cases List.mem_singleton.1 hq; exact hpl e hme))
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < s.g.re ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, k, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨Nat.lt_of_lt_of_le (hw.lt y hm) hw.re, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    -- the gate
    have hg1 : FamHome s1 ∧ FamFr s s1 := by
      rcases hE e hme with ⟨hp, _⟩ | ⟨sp, c, hp, hc, hne, hhs, hnl⟩
      · have hp' : HoonMap.get s.sofp e.o = none := hp
        obtain ⟨e1, e2, h0⟩ := medeGate_noSofp (D := fun y => y = e.o) k e.o e.sure rfl s () s1 h1
          (fun o ho => by rw [ho]; exact hp')
        obtain ⟨b1, b2, b3⟩ := pre.blk e hme hp'
        have G := medeGate_leaf k e.o e.sure s s1.g h0 hok h
          ⟨b1, b2, fun y hy => ⟨(hsreg e hme y hy).1, (hsreg e hme y hy).2, b3 y hy⟩, hndp⟩
          (fun y hy => hy.elim)
        have es : (⟨s1.g, s.soft, s.sofp⟩ : GenSf TM) = s1 := by
          cases s1 with
          | mk g1 a b =>
            have e1' : a = s.soft := e1
            have e2' : b = s.sofp := e2
            subst e1' e2'; rfl
        have a := G.home
        have b := G.fr
        rw [es] at a b
        exact ⟨a, b⟩
      · have hp' : HoonMap.get s.sofp e.o = some sp := hp
        obtain ⟨KB, KH, R, g, _⟩ := medeGate_soft [] c.sur c.b.less h1 hok.nodrop hp' hc hne hnl hndp
          (fun x hx => (hsreg e hme x hx).1) (fun r hr => by cases hr)
        exact FamHome.atMedeLabel g h hok hc hne hhs (fun x hx => (hsreg e hme x hx).2)
          (fun x hx => by
            obtain ⟨c0, hc0, hf⟩ := pre.lab e hme sp hp' x hx
            rw [hc] at hc0; cases hc0; exact hf)
    obtain ⟨hf1, f1⟩ := hg1
    -- the rest of the entries behind the gate
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, ite_eq_right (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    have pre1 : MedeFamPre s1 rest :=
      ⟨fun e' he' hp => by
          have hp0 : HoonMap.get s.sofp e'.o = none := by rw [← hsp e' he']; exact hp
          obtain ⟨b1, b2, b3⟩ := pre.blk e' (List.mem_cons_of_mem _ he') hp0
          refine ⟨by rw [w1.bo]; exact b1, fun o' c1 hc1 hh => ?_, fun y hy =>
            f1.noFam (b3 y hy) (hsreg e' (List.mem_cons_of_mem _ he') y hy).1⟩
          obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
          exact b2 o' c0 hc0 hh,
        fun e' he' sp hp y hy => by
          have hp0 : HoonMap.get s.sofp e'.o = some sp := by rw [← hsp e' he']; exact hp
          obtain ⟨c, hc, hf⟩ := pre.lab e' (List.mem_cons_of_mem _ he') sp hp0 y hy
          exact f1.grow sp.o c y hc hf⟩
    obtain ⟨hf2, f2⟩ := FamHome.atMedeWalkS k rest s1 s' hf1 ok1 h2 (hw'.nextM w1)
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1 (hno _ (List.mem_map_of_mem he'))) hnd.2
      (fun e' he' => w1.plain_next (hpl e' (List.mem_cons_of_mem _ he'))) pre1
    exact ⟨hf2, f1.trans f2 w1.re_le⟩

/-- **The walk of `+mede` over a need, soft labels included, as a step of the families**: from the premises of
`walkM`, the head block a block of the state that is a home block of no open call, and (GOAL-FREE), (PEND-FAM) of the
need. -/
theorem medeS_fam {N : Nat} (k : Noun) (o : Nat) (laz : Lazy LS) (s s' : GenSf TM)
    (hw : walkLazyS (medeGateS k) o laz s = some ((), s')) (hok : StOK s)
    (hwp : WalkPre N s.g (about k o laz whole))
    (hE : ∀ q ∈ about k o laz whole, EntM s q) (hnd : ((about k o laz whole).map (·.o)).Nodup)
    (hpl : ∀ q ∈ about k o laz whole, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ q.o ∧ c.last ≠ q.o)
    (hO : BlkFree s o) (Nf : NeedFam s laz) (hF : FamG s laz) : FamHome s' ∧ FamFr s s' := by
  obtain ⟨hH, hGF, hPF⟩ := hF
  have hmem : ∀ e ∈ (⟨o, default, laz.sure⟩ : LazyEnt LS) :: laz.ents,
      (⟨e.o, e.sure, k, whole⟩ : Req) ∈ about k o laz whole := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem he)
  have hnd' : (o :: (laz.ents.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)).map (·.o)).Nodup := hnd
  rw [List.map_map] at hnd'
  refine FamHome.atMedeWalkS (N := N) k ((⟨o, default, laz.sure⟩ : LazyEnt LS) :: laz.ents) s s' hH hok hw hwp
    (fun e he => hE _ (hmem e he)) hnd' (fun e he => hpl _ (hmem e he)) ⟨fun e he hp => ?_, fun e he sp hp y hy => ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hO.1, hO.2.2, fun y hy => hGF y (Or.inl hy)⟩
    · obtain ⟨a, b, c⟩ := Nf.ent e he
      exact ⟨a hp, Own.noHome b c, fun y hy => hGF y (Or.inr ⟨e, he, hp, hy⟩)⟩
  · rcases List.mem_cons.1 he with rfl | he
    · have hp' : HoonMap.get s.sofp o = some sp := hp
      rw [hO.2.1] at hp'; cases hp'
    · exact hPF e he sp hp y hy

end Formalization.SkaModel.RunSpec
