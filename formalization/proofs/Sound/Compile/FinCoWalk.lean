import proofs.Sound.Compile.FinCoSoft
import proofs.Sound.Compile.FinCoHeads

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (COERCE) at every compile: the walk of `+coerce-lazy` over blocks and soft labels

`+coerce-lazy` walks the sure part of the need at `then.nex` and every entry of the need.  At an
entry at a block it puts ops in front of the block (`coerce_gate`, `proofs/Sound/Compile/FinGate.lean`); at an entry
at a soft label it records requests at the call of the label and puts moves in front of the block of the bond
(`coerceGate_soft`, `proofs/Sound/Compile/FinCoSoft.lean`).  The labels are NOT retired, and no proxy is made.

`+whole-pre` conses what an entry wants whole and the function has in parts alone.  At an entry at a block the
conses go in front of the block, before the ops of the entry.  At an entry at a soft label they go in front of
the HEAD block of the call of the label, and the records and the moves at the block of the bond read the consed
registers: the fact `PB o` of the store at the block of the bond `o` ("the consed registers hold the noun"),
which the ops in front of the head of the call establish.  The conses of the block of the sure need are for
every entry; they go in front of that block last, so they run first.

* Section 1, `WkC`: what such a walk leaves, over the requests `L`: ops `K x` in front of each block; at a block
  that is neither a soft label nor the block of a bond they do what the requests of `L` there do (`OpsSem`); at
  the head block of a call they leave `PB` of the block of its bond (`HeadSem`); at the block of a bond they
  write the nouns `KB x` on a store that meets `P` and `PB x`; and the cut of the recorded nouns is the cut of
  the nouns of the requests of `L` at the labels of the call, up to `KB x` (`CutRel`).  `WkC.of_ops`,
  `WkC.of_gate`, `WkC.append`.
* Section 2: the walk over the entries (`walkEntsC`, `walkC`).
* Section 3, `coerceSim_all`: **`CoerceSim` at every compile**, by `RunS_prepKH`
  (`proofs/Sound/Compile/FinCoHeads.lean`) and `softX_respKRG` (`proofs/Sound/Run/RunCoSoft.lean`).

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

/-- A register that is the destination of no write of `wr` keeps what it has. -/
theorem wr_get_off : ∀ (KB : List (Nat × Noun)) (m : Regs) (x : Nat), (∀ q ∈ KB, q.1 ≠ x) →
    HoonMap.get (wr KB m) x = HoonMap.get m x
  | [], _, _, _ => rfl
  | q :: KB, m, x, h => by
    show HoonMap.get (wr KB (HoonMap.put m q.1 (some q.2))) x = _
    rw [wr_get_off KB _ x (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), HoonMap.get_put,
      ite_eq_right (fun e => h q (List.mem_cons_self ..) e.symm)]

/-- Ops in front of blocks change no proxy. -/
theorem Prep.cond {K : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') : g'.cond = g.cond := by
  have := congrArg Gen.cond h.rest; exact this

/-- The open code of a state with ops in front of its blocks. -/
theorem Prep.unpM {K : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') (o : Nat) :
    HoonMap.get (unpM g') o = (HoonMap.get (unpM g) o).map fun b =>
      ⟨b.par, (K o).map (renPole (unproxy g.cond)) ++ b.body, b.fin⟩ := by
  rw [get_unpM, get_unpM, h.blocks o, h.cond]
  cases HoonMap.get g.blocks o with
  | none => rfl
  | some b => simp [renBlob]

/-- **`?~(kon gen (add-ops o kon))`**: the conses in front of the block `o`. -/
theorem konAdd_prep {o : Nat} {kon : List Pole} {s s' : GenSf TM} (h : konAdd o kon s = some ((), s'))
    (hd : s.g.drop = false) :
    Prep (at1 o kon) s.g s'.g ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ s'.g.re = s.g.re := by
  unfold konAdd at h
  by_cases hk : kon.isEmpty = true
  · rw [ite_eq_left hk] at h
    have e := (pureS_some h).2
    have ek : kon = [] := List.isEmpty_iff.1 hk
    rw [ek, e]
    exact ⟨(Prep.refl s.g).congr (fun y => (at1_nil o y).symm), rfl, rfl, rfl⟩
  · rw [ite_eq_right hk] at h
    obtain ⟨g', h', e⟩ := liftS_some h
    rw [e]
    exact ⟨prep_addOps _ _ _ _ hd h', rfl, rfl, addOps_re h'⟩

/-- **What the ops `K` in front of a block do on a store `m`** that meets `P`: they crash, or they return with
a store that meets `P` and `Q` and has what `m` has at every register from `N` up outside `W`. -/
def HeadSem (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (N : Nat) (W : Nat → Prop) (P Q : Regs → Prop)
    (K : List Pole) (m : Regs) : Prop :=
  (∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st)) ∨
  ∃ m3, runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) ∧ P m3 ∧ Q m3 ∧
    ∀ x, N ≤ x → ¬ W x → HoonMap.get m3 x = HoonMap.get m x

/-- Ops that do what requests do, from the store of the code alone. -/
theorem HeadSem.of_sem {N : Nat} {W : Nat → Prop} {P : Regs → Prop} {K : List Pole} {L : List Req}
    (h : OpsSem N P K L) (hK : ∀ d ∈ K.filterMap Opt.aliasDst, N ≤ d → W d)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (hm : P m) :
    HeadSem O scry st tr N W P (fun _ => True) K m := by
  have k := h.2 O scry st tr m m (Agree.refl N m) hm
  cases e : fills m L with
  | none => rw [e] at k; exact Or.inl k
  | some m2 =>
    rw [e] at k
    obtain ⟨m3, r, _, hp⟩ := k
    refine Or.inr ⟨m3, r, hp, trivial, fun x hx hw => ?_⟩
    exact (runOps_wrote K st m tr _ m3 tr st r).1 x (fun hd => hw (hK x hd hx))

/-- Ops that returned: what they leave. -/
theorem HeadSem.zero_post {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {N : Nat} {W : Nat → Prop}
    {P Q : Regs → Prop} {K : List Pole} {m m3 : Regs} (h : HeadSem O scry st tr N W P Q K m)
    (hr : runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st)) : P m3 ∧ Q m3 := by
  rcases h with ⟨m4, r⟩ | ⟨m4, r, hp, hq, _⟩
  · rw [hr] at r; cases r
  · rw [hr] at r
    cases r
    exact ⟨hp, hq⟩

/-- **Two lists of ops in front of a block**: the ops put later run first. -/
theorem HeadSem.seq {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {N : Nat} {W1 W2 : Nat → Prop}
    {P Q1 Q2 : Regs → Prop} {K1 K2 : List Pole} {m : Regs}
    (h2 : HeadSem O scry st tr N W2 P Q2 K2 m) (hK2 : endsPlain K2 = true)
    (h1 : ∀ m1, P m1 → HeadSem O scry st tr N W1 P Q1 K1 m1)
    (hQ2 : ∀ m1 m3, Q2 m1 → (∀ x, N ≤ x → ¬ W1 x → HoonMap.get m3 x = HoonMap.get m1 x) → Q2 m3) :
    HeadSem O scry st tr N (fun x => W1 x ∨ W2 x) P (fun a => Q1 a ∧ Q2 a) (K2 ++ K1) m := by
  rcases h2 with ⟨m3, r2⟩ | ⟨m1, r2, hp1, hq2, f2⟩
  · exact Or.inl ⟨m3, by rw [runOps_append_end O scry K2 hK2, r2]; rfl⟩
  · rcases h1 m1 hp1 with ⟨m3, r1⟩ | ⟨m3, r1, hp3, hq1, f1⟩
    · exact Or.inl ⟨m3, by rw [runOps_append_end O scry K2 hK2, r2]; exact r1⟩
    · exact Or.inr ⟨m3, by rw [runOps_append_end O scry K2 hK2, r2]; exact r1, hp3, ⟨hq1, hQ2 m1 m3 hq2 f1⟩,
        fun x hx hw => (f1 x hx (fun c => hw (Or.inl c))).trans (f2 x hx (fun c => hw (Or.inr c)))⟩

/-- Ops that do what requests do, and that returned: the store meets `P`. -/
theorem OpsSem.zero_post {N : Nat} {P : Regs → Prop} {K : List Pole} {L : List Req} (h : OpsSem N P K L)
    {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {m m3 : Regs} (hm : P m)
    (hr : runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st)) : P m3 :=
  (HeadSem.zero_post (HeadSem.of_sem (W := fun _ => True) h (fun _ _ _ => trivial) O scry st tr m hm) hr).1

/-- The entry of a block: more of the store behind the ops, from what the run of the ops says. -/
theorem EntryRel.post {O : Oracle σ} {scry : Noun} {N : Nat} {P Q : Regs → Prop} {K : List Pole} {st : σ}
    {tr : Trace} {x : Option Regs} {m' : Regs} {rqs' : List Req} (h : EntryRel O scry N P K st tr x m' rqs')
    (hq : ∀ m2' m3', fills m' rqs' = some m2' →
      runOps O scry st m2' tr K = some (Tone.zero (A 0), m3', tr, st) → P m3' → Q m3') :
    EntryRel O scry N Q K st tr x m' rqs' := by
  unfold EntryRel at h ⊢
  cases x with
  | none => exact h
  | some m2 =>
    obtain ⟨m2', m3', h1, h2, h3, h4⟩ := h
    exact ⟨m2', m3', h1, h2, h3, hq m2' m3' h1 h2 h4⟩

/-- (HEADS): the head block of an open call is no block of a bond. -/
def HeadsNB (s : GenSf TM) : Prop :=
  ∀ o e, HoonMap.get s.soft o = some e → HoonMap.get s.soft e.head = none

theorem headsNB_of {s : GenSf TM} (h : SoftDom s) : HeadsNB s := by
  intro o e he
  obtain ⟨b, hb, _, hf⟩ := (h.shape o e he).head
  exact (h.pred e.head b hb o (by rw [hf]; exact List.mem_singleton.2 rfl) e he).2

/-- **What the walk of `+coerce-lazy` leaves** over the requests `L`, from `s` to `s'`, on stores that meet `P`
(the registers of `ned-final` hold the parts of the subject); `Src` are the registers of `ned-final`, `W` the
registers from `N` up that the walk writes, and `PB o` is what the store at the block of the bond `o` meets
besides `P`: the registers that the walk consed in front of the head of the call of `o` hold their nouns. -/
structure WkC (N : Nat) (P : Regs → Prop) (Src W : Nat → Prop) (PB : Nat → Regs → Prop) (s s' : GenSf TM)
    (L : List Req) (K : Nat → List Pole) (KB : Nat → List (Nat × Noun)) (R : Nat → List Rec) : Prop where
  prep : Prep K s.g { s'.g with cond := s.g.cond }
  cond : ∀ k, HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  sofp : s'.sofp = s.sofp
  soft : ∀ o, HoonMap.get s'.soft o = (HoonMap.get s.soft o).map fun e => { e with req := R o ++ e.req }
  /-- at a block that is no block of a bond and no soft label: the ops do what the requests there do -/
  sem : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s.sofp x = none →
    OpsSem N P ((K x).map (renPole (unproxy s.g.cond))) (L.filter (·.o == x))
  /-- at the block of a bond: the ops write the nouns `KB o` -/
  ksem : ∀ o e, HoonMap.get s.soft o = some e → ∀ m, P m → PB o m →
    lopS ((K o).map (renPole (unproxy s.g.cond))) m = some (wr (KB o) m)
  kp : ∀ o m, P m → PB o m → P (wr (KB o) m) ∧ PB o (wr (KB o) m)
  rp : ∀ o, ∀ z ∈ R o, ∀ y ∈ flattenNeed z.2.1, ∀ m v, P m → PB o m →
    P (HoonMap.put m y (some v)) ∧ PB o (HoonMap.put m y (some v))
  /-- the registers that the walk writes from `N` up are new -/
  wreg : ∀ x, W x → s.g.re ≤ x ∧ x < s'.g.re
  kbreg : ∀ o, ∀ q ∈ KB o, q.1 < N ∨ W q.1
  rreg : ∀ o, ∀ z ∈ R o, ∀ y ∈ flattenNeed z.2.1, y < N ∨ W y
  /-- `PB` reads registers of `ned-final` and new ones only -/
  pbF : ∀ o m m', PB o m → (∀ x, (Src x ∨ (s.g.re ≤ x ∧ x < s'.g.re)) → HoonMap.get m' x = HoonMap.get m x) →
    PB o m'
  /-- the cut of the recorded nouns is the cut of the nouns of the requests at the labels of the call, up to
  the nouns that the ops in front of the block of the bond write -/
  cut : ∀ o e, HoonMap.get s.soft o = some e → ∃ G, pend s L o = some G ∧
    (∀ q ∈ KB o, TReg G q.1 ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re)) ∧
    ∀ (u : Nat → Nat) (m : Regs), (∀ r, N ≤ r → u r = r) → P m → PB o m →
      ∃ AR, (R o).reverse.mapM (takeRec u m) = some AR ∧
        (∀ x, TReg AR x → TReg G x ∨ (s.g.re ≤ x ∧ x < s'.g.re)) ∧
        CutRel (List.range N) (KB o) (cutAll e.sur e.b.less G) (cutAll e.sur e.b.less AR)
  /-- at the head block of the call of the bond `o`: the ops leave `PB o` -/
  head : ∀ o e, HoonMap.get s.soft o = some e → ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace)
    (m : Regs), P m → HeadSem O scry st tr N W P (PB o) ((K e.head).map (renPole (unproxy s.g.cond))) m
  /-- the ops do not end in a call: what stands behind them runs on the store they leave -/
  ends : ∀ x, endsPlain ((K x).map (renPole (unproxy s.g.cond))) = true

namespace WkC

variable {N : Nat} {P : Regs → Prop} {Src W : Nat → Prop} {PB : Nat → Regs → Prop} {s s' : GenSf TM}
  {L : List Req} {K : Nat → List Pole} {KB : Nat → List (Nat × Noun)} {R : Nat → List Rec}

theorem re_le (w : WkC N P Src W PB s s' L K KB R) : s.g.re ≤ s'.g.re := w.prep.re_le

theorem drop (w : WkC N P Src W PB s s' L K KB R) : s'.g.drop = s.g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this

theorem unp (w : WkC N P Src W PB s s' L K KB R) : unproxy s'.g.cond = unproxy s.g.cond :=
  funext fun y => unproxy_congr (w.cond y)

/-- The open code of the state that the walk leaves. -/
theorem unpM (w : WkC N P Src W PB s s' L K KB R) (o : Nat) :
    HoonMap.get (unpM s'.g) o = (HoonMap.get (unpM s.g) o).map fun b =>
      ⟨b.par, (K o).map (renPole (unproxy s.g.cond)) ++ b.body, b.fin⟩ := by
  rw [get_unpM, get_unpM, w.unp]
  have hb : HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ := w.prep.blocks o
  rw [hb]
  cases HoonMap.get s.g.blocks o with
  | none => rfl
  | some b => simp [renBlob]

theorem headsNB (w : WkC N P Src W PB s s' L K KB R) (h : HeadsNB s) : HeadsNB s' := by
  intro o e' he'
  rw [w.soft] at he'
  cases he : HoonMap.get s.soft o with
  | none => rw [he] at he'; cases he'
  | some e =>
    rw [he] at he'
    have e1 : e' = { e with req := R o ++ e.req } := (Option.some.inj he').symm
    rw [e1, w.soft]
    show (HoonMap.get s.soft e.head).map _ = none
    rw [h o e he]
    rfl

end WkC

/-- A walk that makes no proxy changes no proxy. -/
theorem wk_cond_same {N : Nat} {P : Regs → Prop} {g g' : Gen TM} {L : List Req} {K : Nat → List Pole}
    (w : Wk N P (fun _ => False) g g' L K) (hck : ∀ k e, HoonMap.get g.cond k = some e → k < g.re) :
    ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k := by
  intro k
  cases hk : HoonMap.get g'.cond k with
  | none =>
    by_cases hlt : k < g.re
    · rw [← w.cond_old k hlt, hk]
    · cases hk0 : HoonMap.get g.cond k with
      | none => rfl
      | some e => exact absurd (hck k e hk0) hlt
  | some e =>
    rcases w.cond_new k e hk with h | ⟨_, _, _, q', _, hF, _⟩
    · exact h.symm
    · exact hF.elim

/-- The destinations of the ops of a walk that makes no proxy, in the open code: they are the destinations as
written, each a register of a request or a new one. -/
theorem wk_dsts {N : Nat} {P : Regs → Prop} {g g' : Gen TM} {L : List Req} {K : Nat → List Pole}
    (w : Wk N P (fun _ => False) g g' L K) (hcond : ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k)
    (hlt : ∀ r ∈ regsOf L, r < N) :
    ∀ x, ∀ d ∈ ((K x).map (renPole (unproxy g.cond))).filterMap Opt.aliasDst,
      (d < N ∨ (g.re ≤ d ∧ d < g'.re)) ∧ d ∈ (K x).filterMap Opt.aliasDst := by
  intro x d hd
  obtain ⟨p', hp', hpd⟩ := List.mem_filterMap.1 hd
  obtain ⟨p, hp0, e⟩ := List.mem_map.1 hp'
  have hren : Opt.aliasDst (renPole (unproxy g.cond) p) = (Opt.aliasDst p).map (unproxy g.cond) := by
    cases p <;> rfl
  rw [← e, hren] at hpd
  cases hd1 : Opt.aliasDst p with
  | none => rw [hd1] at hpd; simp at hpd
  | some d0 =>
    rw [hd1] at hpd
    obtain ⟨hc0, hr0⟩ := w.dfs x p hp0 d0 hd1
    have hlt0 := w.regs x p hp0 d0 (aliasDst_mem hd1)
    have hfx : unproxy g.cond d0 = d0 := unproxy_fix (by rw [← hcond d0]; exact hc0)
    have edd : d = d0 := by
      have h3 : some (unproxy g.cond d0) = some d := hpd
      rw [hfx] at h3
      exact (Option.some.inj h3).symm
    rw [edd]
    refine ⟨?_, List.mem_filterMap.2 ⟨p, hp0, hd1⟩⟩
    rcases hr0 with hr0 | hr0
    · exact Or.inr ⟨hr0, hlt0⟩
    · exact Or.inl (hlt d0 hr0)

/-- The walk over no request. -/
theorem WkC.zero (N : Nat) (P : Regs → Prop) (Src : Nat → Prop) (s : GenSf TM) :
    WkC N P Src (fun _ => False) (fun _ _ => True) s s [] (fun _ => []) (fun _ => []) (fun _ => []) := by
  refine ⟨Prep.refl s.g, fun _ => rfl, rfl, fun o => ?_, fun _ _ _ => OpsSem.nil N P, fun _ _ _ _ _ _ => rfl,
    fun _ _ h _ => ⟨h, trivial⟩, fun _ z hz => (by cases hz), fun _ h => h.elim, fun _ q hq => (by cases hq),
    fun _ z hz => (by cases hz), fun _ _ _ _ _ => trivial, fun o e _ => ?_,
    fun o e _ σ' O scry st tr m hm => Or.inr ⟨m, runOps_nil O scry st m tr, hm, trivial, fun _ _ _ => rfl⟩,
    fun _ => rfl⟩
  · cases HoonMap.get s.soft o <;> rfl
  · exact ⟨[], rfl, fun q hq => (by cases hq), fun u m _ _ _ =>
      ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩⟩

/-- **The walk at an entry at a block** (no soft label, no block of a bond), from ops `K` in front of blocks
that do what the request does and make no proxy: no record, no op in front of the block of a bond. -/
theorem WkC.of_ops {N : Nat} {P : Regs → Prop} {Src : Nat → Prop} {s : GenSf TM} {g' : Gen TM} {q : Req}
    {K : Nat → List Pole} (hN : N ≤ s.g.re)
    (hprep : Prep K s.g { g' with cond := s.g.cond })
    (hcond : ∀ k, HoonMap.get g'.cond k = HoonMap.get s.g.cond k)
    (hnil : ∀ x, ([q].filter (·.o == x)) = [] → K x = [])
    (hsem : ∀ x, OpsSem N P ((K x).map (renPole (unproxy s.g.cond))) ([q].filter (·.o == x)))
    (hdst : ∀ x, ∀ d ∈ ((K x).map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst,
      d < N ∨ (s.g.re ≤ d ∧ d < g'.re))
    (hp : HoonMap.get s.sofp q.o = none) (hs : HoonMap.get s.soft q.o = none) :
    WkC N P Src
      (fun d => s.g.re ≤ d ∧ ∃ x, d ∈ ((K x).map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
      (fun _ _ => True) s ⟨g', s.soft, s.sofp⟩ [q] K (fun _ => []) (fun _ => []) := by
  refine ⟨hprep, hcond, rfl, fun o => ?_, fun x _ _ => hsem x, fun o e he m _ _ => ?_,
    fun _ _ h _ => ⟨h, trivial⟩, fun _ z hz => (by cases hz), fun x hx => ?_, fun _ q hq => (by cases hq),
    fun _ z hz => (by cases hz), fun _ _ _ _ _ => trivial, fun o e he => ?_,
    fun o e he σ' O scry st tr m hm => ?_, fun x => (hsem x).1⟩
  · show HoonMap.get s.soft o = _
    cases HoonMap.get s.soft o <;> rfl
  · have hK : K o = [] := hnil o (filter_o_nil (fun q' hq' e' => by
      rw [List.mem_singleton] at hq'
      subst hq'
      rw [e', he] at hs; cases hs))
    rw [hK]; rfl
  · obtain ⟨h1, x', h2⟩ := hx
    rcases hdst x' x h2 with h | h
    · exact absurd h (by omega)
    · exact h
  · have hb : atBond s o q = false := by simp [atBond, hp]
    refine ⟨[], by rw [pend_one, hb]; simp, fun q' hq' => (by cases hq'), fun u m _ _ _ =>
      ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩⟩
  · exact HeadSem.of_sem (hsem e.head) (fun d hd hdN => by
      rcases hdst e.head d hd with h | h
      · exact absurd h (by omega)
      · exact ⟨h.1, e.head, hd⟩) O scry st tr m hm

/-- **The walk at an entry at a soft label**, from `GateC` (`coerceGate_soft`): ops in front of the block of
the bond of the call of the label, records at that call, and the conses `kon` of `+whole-pre` in front of the
head block of the call, which leave the consed registers of `bot` holding their nouns at the block of the
bond. -/
theorem WkC.of_gate {N : Nat} {nedF bot : Need} {s s4 s' : GenSf TM} {ga gb : Gen TM} {l : Nat} {su : Sure LS}
    {subj : Noun} {sp : SoftPart} {c : SoftCall} {K kon : List Pole} {KB : List (Nat × Noun)} {R : List Rec}
    (hG : GateC (List.range N) c.sur c.b.less (fun m => Holds nedF subj m ∧ Holds bot subj m)
      (· ∈ flattenNeed bot) ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ sp c s s4 K KB R
      (fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)))
    (hk : KonSem ga gb nedF bot kon) (hga : s.g.re ≤ ga.re) (hgb : gb.re = s4.g.re)
    (hpk : Prep (at1 c.head kon) s4.g s'.g) (hso : s'.soft = s4.soft) (hsp : s'.sofp = s4.sofp)
    (hre : s'.g.re = s4.g.re)
    (hp : HoonMap.get s.sofp l = some sp) (hc : HoonMap.get s.soft sp.o = some c) (hnl : noLax su.ned = true)
    (hhd : ∀ o e, HoonMap.get s.soft o = some e → e.head ≠ sp.o)
    (hch : HoonMap.get s.soft c.head = none)
    (hN : N ≤ s.g.re) (hsu : ∀ r ∈ flattenNeed su.ned, r < N)
    (hnF : ∀ r ∈ flattenNeed nedF, N ≤ r ∧ r < s.g.re)
    (hfix : ∀ r, (r ∈ flattenNeed su.ned ∨ r ∈ flattenNeed nedF ∨ s.g.re ≤ r) → HoonMap.get s.g.cond r = none) :
    WkC N (fun a => Holds nedF subj a) (· ∈ flattenNeed nedF) (fun x => s.g.re ≤ x ∧ x < s'.g.re)
      (fun y m => y = sp.o → Holds bot subj m) s s'
      [⟨l, su, subj, whole⟩] (fun y => at1 c.head kon y ++ (if y = sp.o then K else []))
      (fun y => if y = sp.o then KB else []) (fun y => if y = sp.o then R else []) := by
  have hgab := hk.re_le
  have hcond4 : s4.g.cond = s.g.cond := hG.prep.cond
  have hcond : s'.g.cond = s.g.cond := hpk.cond.trans hcond4
  have hT : takePend s ⟨l, su, subj, whole⟩ = some ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ := by
    simp [takePend, hp, hnl]
  have hne : c.head ≠ sp.o := hhd sp.o c hc
  -- the registers
  have hbotN : ∀ r ∈ flattenNeed bot, N ≤ r := fun r hr => by
    rcases hk.regsB r hr with h | h
    · exact (hnF r h).1
    · omega
  have hDF : ∀ x, (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)) → x ∉ flattenNeed nedF := by
    intro x hx hF
    have := hnF x hF
    rcases hx with hx | hx
    · have := hsu x hx; omega
    · omega
  have hDB : ∀ x, (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)) → x ∉ flattenNeed bot := by
    intro x hx hB
    rcases hk.regsB x hB with h | h
    · exact hDF x hx h
    · rcases hx with hx | hx
      · have := hsu x hx; omega
      · omega
  have hDW : ∀ x, (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)) → x < N ∨ (s.g.re ≤ x ∧ x < s'.g.re) := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hsu x hx)
    · exact Or.inr ⟨hx.1, by omega⟩
  have hPw : ∀ (m : Regs) (x : Nat) (w : Noun), (Holds nedF subj m ∧ Holds bot subj m) →
      (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)) →
      (Holds nedF subj (HoonMap.put m x (some w)) ∧ Holds bot subj (HoonMap.put m x (some w))) :=
    fun m x w hm hx => ⟨hm.1.put (hDF x hx) _, hm.2.put (hDB x hx) _⟩
  -- the ops as they are in the open code
  have hidK : K.map (renPole (unproxy s.g.cond)) = K := map_ren_id (fun p hp' r hr => unproxy_fix (hfix r (by
    rcases hG.kreg p hp' r hr with h | h
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h.1)
    · rcases hk.regsB r h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by omega)))))
  have hidk : kon.map (renPole (unproxy s.g.cond)) = kon := map_ren_id (fun p hp' r hr => unproxy_fix (hfix r (by
    rcases (hk.regs p hp' r hr).2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by omega)))))
  have eK : ∀ y, y ≠ sp.o → (at1 c.head kon y ++ (if y = sp.o then K else [])) = at1 c.head kon y := by
    intro y hy; rw [ite_eq_right hy, List.append_nil]
  have e1 : at1 c.head kon c.head = kon := by unfold at1; rw [ite_eq_left rfl]
  have e0 : ∀ y, y ≠ c.head → at1 c.head kon y = [] := fun y hy => by unfold at1; rw [ite_eq_right hy]
  have eB : (at1 c.head kon sp.o ++ (if sp.o = sp.o then K else [])) = K := by
    rw [e0 sp.o (Ne.symm hne), ite_eq_left rfl, List.nil_append]
  refine ⟨(hG.prep.trans hpk).recond s.g.cond, fun k => by rw [hcond], hsp.trans hG.sofp, fun o => ?_,
    fun x hxs hxp => ?_, fun o e he m hm hpb => ?_, fun o m hm hpb => ?_, fun o z hz y hy m v hm hpb => ?_,
    fun x hx => hx, fun o q hq => ?_, fun o z hz y hy => ?_, fun o m m' hpb hag ho => ?_, fun o e he => ?_,
    fun o e he σ' O scry st tr m hm => ?_, fun y => ?_⟩
  · rw [hso, hG.soft o]
    by_cases h : o = sp.o
    · subst h; rw [ite_eq_left rfl, hc]; simp
    · rw [ite_eq_right h]
      cases HoonMap.get s.soft o <;> simp [h]
  · have h1 : x ≠ sp.o := fun e => by rw [e, hc] at hxs; cases hxs
    have h2 : ([⟨l, su, subj, whole⟩] : List Req).filter (·.o == x) = [] := filter_o_nil (fun q hq e => by
      rw [List.mem_singleton] at hq
      subst hq
      have e' : l = x := e
      rw [← e', hp] at hxp; cases hxp)
    rw [h2, eK x h1]
    rcases Classical.em (x = c.head) with h3 | h3
    · rw [h3, e1, hidk, ← List.append_nil kon]
      exact opsSem_kon hk (Nat.le_trans hN hga) (@OpsSem.nil _ _ N _)
    · rw [e0 x h3]
      exact @OpsSem.nil _ _ N _
  · by_cases h : o = sp.o
    · rw [h, eB, hidK, ite_eq_left rfl]
      exact hG.ksem m ⟨hm, hpb h⟩
    · have h3 : o ≠ c.head := fun e' => by rw [e', hch] at he; cases he
      rw [eK o h, e0 o h3]
      simp only [ite_eq_right h]
      rfl
  · by_cases h : o = sp.o
    · simp only [ite_eq_left h]
      have a := wr_keeps (P := fun m => Holds nedF subj m ∧ Holds bot subj m)
        (D := fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)) hPw KB m hG.kb ⟨hm, hpb h⟩
      exact ⟨a.1, fun _ => a.2⟩
    · simp only [ite_eq_right h]; exact ⟨hm, hpb⟩
  · by_cases h : o = sp.o
    · simp only [ite_eq_left h] at hz
      have a := hPw m y v ⟨hm, hpb h⟩ ((hG.recs z hz).2 y hy)
      exact ⟨a.1, fun _ => a.2⟩
    · simp only [ite_eq_right h] at hz; cases hz
  · by_cases h : o = sp.o
    · simp only [ite_eq_left h] at hq
      exact hDW _ (hG.kb q hq)
    · simp only [ite_eq_right h] at hq; cases hq
  · by_cases h : o = sp.o
    · simp only [ite_eq_left h] at hz
      exact hDW _ ((hG.recs z hz).2 y hy)
    · simp only [ite_eq_right h] at hz; cases hz
  · refine Holds.congr bot subj m m' (fun x hx => hag x ?_) (hpb ho)
    rcases hk.regsB x hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  · by_cases h : o = sp.o
    · simp only [ite_eq_left h]
      subst h
      have hec : e = c := by rw [hc] at he; exact (Option.some.inj he).symm
      subst hec
      have hb : atBond s sp.o ⟨l, su, subj, whole⟩ = true := by simp [atBond, hp]
      refine ⟨[⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩], by rw [pend_one, ite_eq_left hb, hT]; rfl,
        fun q hq => ?_, fun u m hu hm hpb => ?_⟩
      · rcases hG.kb q hq with h1 | h1
        · exact Or.inl ⟨_, List.mem_singleton.2 rfl, h1⟩
        · exact Or.inr ⟨h1.1, by omega⟩
      · obtain ⟨AR, h1, h2, h3⟩ := hG.cut u m (fun r hr => hu r (hbotN r hr)) ⟨hm, hpb rfl⟩
        refine ⟨AR, h1, fun x hx => ?_, CutRel.one h3⟩
        obtain ⟨t, ht, hx'⟩ := hx
        rcases h2 t ht x hx' with h4 | h4
        · exact Or.inl ⟨_, List.mem_singleton.2 rfl, h4⟩
        · exact Or.inr ⟨h4.1, by omega⟩
    · have hb : atBond s o ⟨l, su, subj, whole⟩ = false := by
        simp [atBond, hp]; exact fun e' => h e'.symm
      refine ⟨[], by rw [pend_one, hb]; simp, fun q hq => ?_, fun u m _ _ _ => ?_⟩
      · simp only [ite_eq_right h] at hq; cases hq
      · simp only [ite_eq_right h]
        exact ⟨[], rfl, fun x hx => (by obtain ⟨t, ht, _⟩ := hx; cases ht), CutRel.same _ _⟩
  · have hho : e.head ≠ sp.o := hhd o e he
    rw [eK e.head hho]
    by_cases h3 : e.head = c.head
    · rw [h3, e1, hidk]
      obtain ⟨M2, r2, f2, H2⟩ := hk.sem O scry st tr subj m hm
      exact Or.inr ⟨M2, r2, hk.back subj M2 H2, fun _ => H2, fun x hx hw =>
        f2 x (by
          by_cases hx1 : x < ga.re
          · exact Or.inl hx1
          · by_cases hx2 : gb.re ≤ x
            · exact Or.inr hx2
            · exact absurd ⟨by omega, by omega⟩ hw)⟩
    · rw [e0 e.head h3]
      refine Or.inr ⟨m, runOps_nil O scry st m tr, hm, fun ho => ?_, fun _ _ _ => rfl⟩
      rw [ho, hc] at he
      have hec : c = e := Option.some.inj he
      rw [hec] at h3
      exact absurd rfl h3
  · by_cases h : y = sp.o
    · rw [h, eB]; exact (hG.plain.ren _).ends
    · rw [eK y h]
      by_cases h3 : y = c.head
      · rw [h3, e1]; exact (hk.plain.ren _).ends
      · rw [e0 y h3]; rfl

/-- **Two walks one after the other**, over requests apart in their registers, which are below `re-gen`; the
registers of `ned-final` are from `N` up and below `re-gen` behind the first walk, and the first walk writes
none of them. -/
theorem WkC.append {N : Nat} {P : Regs → Prop} {Src W1 W2 : Nat → Prop} {PB1 PB2 : Nat → Regs → Prop}
    {s s1 s2 : GenSf TM} {L1 L2 : List Req}
    {K1 K2 : Nat → List Pole} {KB1 KB2 : Nat → List (Nat × Noun)} {R1 R2 : Nat → List Rec}
    (h1 : WkC N P Src W1 PB1 s s1 L1 K1 KB1 R1) (h2 : WkC N P Src W2 PB2 s1 s2 L2 K2 KB2 R2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hlt1 : ∀ q ∈ L1, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hlt2 : ∀ q ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hSrc : ∀ x, Src x → N ≤ x ∧ x < s1.g.re) (hWS : ∀ x, W1 x → ¬ Src x) (hN : N ≤ s.g.re) :
    WkC N P Src (fun x => W1 x ∨ W2 x) (fun o m => PB1 o m ∧ PB2 o m) s s2 (L1 ++ L2) (fun x => K2 x ++ K1 x)
      (fun x => KB2 x ++ KB1 x) (fun x => R2 x ++ R1 x) := by
  have hre1 := h1.re_le
  have hre2 := h2.re_le
  -- what the second walk writes the fact of the first does not read, and the other way round
  have off1 : ∀ y x, (y < N ∨ W2 y) → (Src x ∨ (s.g.re ≤ x ∧ x < s1.g.re)) → y ≠ x := by
    intro y x hy hx e
    rcases hy with hy | hy
    · rcases hx with hx | hx
      · have := (hSrc x hx).1; omega
      · omega
    · have := (h2.wreg y hy).1
      rcases hx with hx | hx
      · have := (hSrc x hx).2; omega
      · omega
  have off2 : ∀ y x, (y < N ∨ W1 y) → (Src x ∨ (s1.g.re ≤ x ∧ x < s2.g.re)) → y ≠ x := by
    intro y x hy hx e
    rcases hy with hy | hy
    · rcases hx with hx | hx
      · have := (hSrc x hx).1; omega
      · omega
    · rcases hx with hx | hx
      · exact hWS y hy (by rw [e]; exact hx)
      · have := (h1.wreg y hy).2; omega
  refine ⟨h1.prep.trans (h2.prep.recond s.g.cond), fun k => (h2.cond k).trans (h1.cond k),
    h2.sofp.trans h1.sofp, fun o => ?_, fun x hxs hxp => ?_, fun o e he m hm hpb => ?_, fun o m hm hpb => ?_,
    fun o z hz y hy m v hm hpb => ?_, fun x hx => ?_, fun o q hq => ?_, fun o z hz y hy => ?_,
    fun o m m' hpb hag => ?_, fun o e he => ?_, fun o e he σ' O scry st tr m hm => ?_, fun x => ?_⟩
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
    have e2 := h2.ksem o _ he1 m hm hpb.2
    rw [h1.unp] at e2
    have b1 : PB1 o (wr (KB2 o) m) := h1.pbF o m _ hpb.1 (fun x hx =>
      wr_get_off _ _ _ (fun q hq => off1 _ _ (h2.kbreg o q hq) hx))
    show lopS ((K2 o ++ K1 o).map _) m = some (wr (KB2 o ++ KB1 o) m)
    rw [List.map_append, lopS_append, e2]
    simp only [Option.bind_some]
    rw [h1.ksem o e he _ (h2.kp o m hm hpb.2).1 b1, wr_append]
  · show P (wr (KB2 o ++ KB1 o) m) ∧ PB1 o (wr (KB2 o ++ KB1 o) m) ∧ PB2 o (wr (KB2 o ++ KB1 o) m)
    rw [wr_append]
    have a2 := h2.kp o m hm hpb.2
    have b1 : PB1 o (wr (KB2 o) m) := h1.pbF o m _ hpb.1 (fun x hx =>
      wr_get_off _ _ _ (fun q hq => off1 _ _ (h2.kbreg o q hq) hx))
    have a1 := h1.kp o _ a2.1 b1
    exact ⟨a1.1, a1.2, h2.pbF o _ _ a2.2 (fun x hx =>
      wr_get_off _ _ _ (fun q hq => off2 _ _ (h1.kbreg o q hq) hx))⟩
  · rcases List.mem_append.1 hz with hz | hz
    · have a := h2.rp o z hz y hy m v hm hpb.2
      exact ⟨a.1, h1.pbF o m _ hpb.1 (fun x hx => by
        rw [HoonMap.get_put, ite_eq_right (fun e => off1 y x (h2.rreg o z hz y hy) hx e.symm)]), a.2⟩
    · have a := h1.rp o z hz y hy m v hm hpb.1
      exact ⟨a.1, a.2, h2.pbF o m _ hpb.2 (fun x hx => by
        rw [HoonMap.get_put, ite_eq_right (fun e => off2 y x (h1.rreg o z hz y hy) hx e.symm)])⟩
  · rcases hx with hx | hx
    · have := h1.wreg x hx
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hre2⟩
    · have := h2.wreg x hx
      exact ⟨Nat.le_trans hre1 this.1, this.2⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact (h2.kbreg o q hq).imp id Or.inr
    · exact (h1.kbreg o q hq).imp id Or.inl
  · rcases List.mem_append.1 hz with hz | hz
    · exact (h2.rreg o z hz y hy).imp id Or.inr
    · exact (h1.rreg o z hz y hy).imp id Or.inl
  · exact ⟨h1.pbF o m m' hpb.1 (fun x hx => hag x (hx.imp id (fun c => ⟨c.1, Nat.lt_of_lt_of_le c.2 hre2⟩))),
      h2.pbF o m m' hpb.2 (fun x hx => hag x (hx.imp id (fun c => ⟨Nat.le_trans hre1 c.1, c.2⟩)))⟩
  · have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    obtain ⟨G1, hG1, hkb1, hc1⟩ := h1.cut o e he
    obtain ⟨G2, hG2, hkb2, hc2⟩ := h2.cut o _ he1
    have hG2' : pend s L2 o = some G2 := by rw [← pend_sofp h1.sofp]; exact hG2
    have hG : pend s (L1 ++ L2) o = some (G1 ++ G2) := by rw [pend_append, hG1, hG2']; rfl
    have hg1 : ∀ x, TReg G1 x → x < s.g.re := fun x hx => by
      obtain ⟨q, hq, hr⟩ := treg_pend hG1 hx; exact hlt1 q hq x hr
    have hg2 : ∀ x, TReg G2 x → x < s.g.re := fun x hx => by
      obtain ⟨q, hq, hr⟩ := treg_pend hG2' hx; exact hlt2 q hq x hr
    refine ⟨G1 ++ G2, hG, fun q hq => ?_, fun u m hu hm hpb => ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · rcases hkb2 q hq with h | h
        · exact Or.inl (treg_append.2 (Or.inr h))
        · exact Or.inr ⟨Nat.le_trans hre1 h.1, h.2⟩
      · rcases hkb1 q hq with h | h
        · exact Or.inl (treg_append.2 (Or.inl h))
        · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 hre2⟩
    · obtain ⟨AR1, hAR1, ha1, cr1⟩ := hc1 u m hu hm hpb.1
      obtain ⟨AR2, hAR2, ha2, cr2⟩ := hc2 u m hu hm hpb.2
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
  · have he1 : HoonMap.get s1.soft o = some { e with req := R1 o ++ e.req } := by rw [h1.soft, he]; rfl
    have a2 : HeadSem O scry st tr N W2 P (PB2 o) ((K2 e.head).map (renPole (unproxy s.g.cond))) m := by
      have a := h2.head o _ he1 O scry st tr m hm
      rw [h1.unp] at a
      exact a
    show HeadSem O scry st tr N _ P _ ((K2 e.head ++ K1 e.head).map _) m
    rw [List.map_append]
    refine HeadSem.seq a2 (h1.unp ▸ h2.ends e.head) (fun m1 hm1 => h1.head o e he O scry st tr m1 hm1) (fun m1 m3 hq f1 => ?_)
    refine h2.pbF o m1 m3 hq (fun x hx => f1 x ?_ ?_)
    · rcases hx with hx | hx
      · exact (hSrc x hx).1
      · omega
    · intro hw
      rcases hx with hx | hx
      · exact hWS x hw hx
      · have := (h1.wreg x hw).2; omega
  · show endsPlain ((K2 x ++ K1 x).map _) = true
    rw [List.map_append]
    exact endsPlain_app (h1.ends x) (h1.unp ▸ h2.ends x)

/-! ## 2. The walk over the entries -/

/-- **What the walk assumes of an entry**: at a block that is no block of a bond, with (LAXFLAT); or at a soft
label of an open call, with no `%lax` in its need. -/
def EntC (s : GenSf TM) (o : Nat) (su : Sure LS) : Prop :=
  (HoonMap.get s.sofp o = none ∧ HoonMap.get s.soft o = none ∧ laxFlat su.ned = true) ∨
  (∃ sp c, HoonMap.get s.sofp o = some sp ∧ HoonMap.get s.soft sp.o = some c ∧ noLax su.ned = true)

section next

variable {N : Nat} {P : Regs → Prop} {Src W : Nat → Prop} {PB : Nat → Regs → Prop} {s s' : GenSf TM}
  {L : List Req} {K : Nat → List Pole} {KB : Nat → List (Nat × Noun)} {R : Nat → List Rec}

theorem EntC.next {o : Nat} {su : Sure LS} (h : EntC s o su) (w : WkC N P Src W PB s s' L K KB R) :
    EntC s' o su := by
  rcases h with ⟨hp, hs, hl⟩ | ⟨sp, c, hp, hc, hl⟩
  · exact Or.inl ⟨by rw [w.sofp]; exact hp, by rw [w.soft, hs]; rfl, hl⟩
  · exact Or.inr ⟨sp, { c with req := R sp.o ++ c.req }, by rw [w.sofp]; exact hp, by rw [w.soft, hc]; rfl, hl⟩

theorem CoJ.nextC {nedF : Need} (h : CoJ N nedF s.g) (w : WkC N P Src W PB s s' L K KB R) : CoJ N nedF s'.g :=
  fun y hy => ⟨(h y hy).1, Nat.lt_of_lt_of_le (h y hy).2.1 w.re_le, by rw [w.cond]; exact (h y hy).2.2⟩

/-- After a walk over the first requests, the state is good for a walk over the rest. -/
theorem WalkPre.nextC {L2 : List Req} (h : WalkPre N s.g (L ++ L2)) (w : WkC N P Src W PB s s' L K KB R) :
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

/-- **`+coerce-sure` at one entry and its conses**, at a block or at a soft label. -/
theorem wkC_entry {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} {o : Nat} {su : Sure LS}
    {s s' : GenSf TM} (hcn : capeNorm less = true) (hfc : FitsCape less d subj) (hfit : fits nedF subj = true)
    (h : coerceEntS nedF less o su s = some ((), s'))
    (hJ : CoJ N nedF s.g) (hw : WalkPre N s.g [⟨o, su, subj, whole⟩]) (hE : EntC s o su) (hH : HeadsNB s) :
    ∃ fe W PB K KB R, WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) W PB s s'
      [⟨o, su, subj, fe⟩] K KB R := by
  have hmem : ∀ x ∈ flattenNeed su.ned, x ∈ regsOf [(⟨o, su, subj, whole⟩ : Req)] := fun x hx =>
    mem_regsOf.2 ⟨_, List.mem_singleton.2 rfl, hx⟩
  have hN : N ≤ s.g.re := hw.re
  have hnew : ∀ r, s.g.re ≤ r → HoonMap.get s.g.cond r = none := fun r hr => by
    cases hk : HoonMap.get s.g.cond r with
    | none => rfl
    | some e => have := hw.ck r e hk; omega
  unfold coerceEntS at h
  obtain ⟨r, s1, h1, h2⟩ := bindS_some h
  obtain ⟨r1, kon⟩ := r
  have h2' : konAdd o kon s1 = some ((), s') := h2
  rcases hE with ⟨hp, hs, hlf⟩ | ⟨sp, c, hp, hc, hnl⟩
  · obtain ⟨g', hg, e1⟩ := coerceLazyS_block hp h1
    obtain ⟨ga, gb, fe, K0, KS, hga, hgb, w, _, _⟩ :=
      coerce_gate N nedF less d subj hcn hfc o su s.g g' (r1, kon) hg hlf hJ hw
    have KS' : KonSem ga gb nedF r1 kon := KS
    have w' : Wk N (fun a => Holds r1 subj a) (fun _ => False) s.g g' [⟨o, su, subj, fe⟩] (at1 o K0) := w
    rw [e1] at h2'
    have hd' : g'.drop = false := by rw [w'.drop]; exact hw.drop
    obtain ⟨hpk, hso, hsp, hre⟩ := konAdd_prep h2' hd'
    have hpk' : Prep (at1 o kon) g' s'.g := hpk
    have hre' : s'.g.re = g'.re := hre
    have hcondw := wk_cond_same w' hw.ck
    have hunp : unproxy g'.cond = unproxy s.g.cond := funext fun y => unproxy_congr (hcondw y)
    have hgab := KS'.re_le
    have hidk : kon.map (renPole (unproxy s.g.cond)) = kon := map_ren_id (fun p hp' r hr => unproxy_fix (by
      rcases (KS'.regs p hp' r hr).2 with h | h
      · exact (hJ r h).2.2
      · exact hnew r (by omega)))
    have hsemo : OpsSem N (fun a => Holds r1 subj a) ((at1 o K0 o).map (renPole (unproxy s.g.cond)))
        ([(⟨o, su, subj, fe⟩ : Req)].filter (·.o == o)) := by
      rw [← hunp]; exact w'.sem o
    have eo : (at1 o (kon ++ K0) o).map (renPole (unproxy s.g.cond)) =
        kon ++ (at1 o K0 o).map (renPole (unproxy s.g.cond)) := by
      unfold at1; rw [ite_eq_left rfl, ite_eq_left rfl, List.map_append, hidk]
    have en : ∀ x, x ≠ o → at1 o (kon ++ K0) x = [] := fun x hx => by unfold at1; rw [ite_eq_right hx]
    have es : s' = ⟨s'.g, s.soft, s.sofp⟩ := by
      cases s' with
      | mk g2 so2 sp2 =>
        have e2 : so2 = s.soft := hso
        have e3 : sp2 = s.sofp := hsp
        rw [e2, e3]
    rw [es]
    refine ⟨fe, _, _, _, _, _, WkC.of_ops (K := at1 o (kon ++ K0)) hN
      ((w'.prep.trans (hpk'.recond s.g.cond)).congr (fun x => at1_append o kon K0 x))
      (fun k => by rw [hpk'.cond]; exact hcondw k) (fun x hx => ?_) (fun x => ?_) (fun x dd hdd => ?_) hp hs⟩
    · have hxo : x ≠ o := fun e => List.filter_eq_nil_iff.1 hx _ (List.mem_singleton.2 rfl) (by
        show (o == x) = true
        rw [e]; exact beq_self_eq_true o)
      exact en x hxo
    · rcases Classical.em (x = o) with hxo | hxo
      · rw [hxo, eo]
        exact opsSem_kon KS' (Nat.le_trans hN hga) hsemo
      · have e2 : ([(⟨o, su, subj, fe⟩ : Req)].filter (·.o == x)) = [] := filter_o_nil (fun q hq e => by
          rw [List.mem_singleton] at hq; subst hq; exact hxo e.symm)
        rw [en x hxo, e2]
        exact @OpsSem.nil _ _ N _
    · by_cases hxo : x = o
      · rw [hxo, eo, List.filterMap_append] at hdd
        rcases List.mem_append.1 hdd with hdd | hdd
        · have := KS'.dst.2 dd hdd
          exact Or.inr ⟨by omega, by omega⟩
        · have := (wk_dsts w' hcondw (fun r hr => hw.lt r hr) o dd hdd).1
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
      · rw [en x hxo] at hdd; cases hdd
  · have hlt : ∀ x ∈ flattenNeed su.ned, x < N := fun x hx => hw.lt x (hmem x hx)
    obtain ⟨bot, kon', ga, gb, s4, K, KB, R, hr, KS, hga, hgb, hG, hpk, hso, hsp, hre⟩ :=
      coerceGate_soft (List.range N) c.sur c.b.less h1 hw.drop hp hc hcn hfc hfit hnl
        (by have := hw.nodup; simpa [regsOf] using this)
        (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hw.re)
        (fun r hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) hw.re)
        (fun x hx => ⟨(hJ x hx).2.1, fun h' => by have := hlt x h'; have := (hJ x hx).1; omega⟩)
    have ek : kon = [] := congrArg Prod.snd hr
    rw [ek] at h2'
    have h2'' : (pure () : CMS TM Unit) s1 = some ((), s') := h2'
    have es : s' = s1 := (pureS_some h2'').2
    rw [es]
    refine ⟨whole, _, _, _, _, _, WkC.of_gate hG KS hga hgb hpk hso hsp hre hp hc hnl (fun y e he e' => ?_)
      (hH sp.o c hc) hN hlt (fun r hr => ⟨(hJ r hr).1, (hJ r hr).2.1⟩) (fun r hr => ?_)⟩
    · have := hH y e he
      rw [e', hc] at this
      cases this
    · rcases hr with hr | hr | hr
      · exact hw.nc r (hmem r hr)
      · exact (hJ r hr).2.2
      · exact hnew r hr

/-- **The `roll` of `+coerce-lazy` over the entries.** -/
theorem walkEntsC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} (hcn : capeNorm less = true)
    (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (coerceEntS nedF less) es s = some ((), s') → CoJ N nedF s.g →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, subj, whole⟩) → (∀ e ∈ es, EntC s e.o e.sure) → HeadsNB s →
    ∃ L' W PB K KB R, Reform (fun _ => True) (es.map fun e => ⟨e.o, e.sure, subj, whole⟩) L' ∧
      WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) W PB s s' L' K KB R
  | [], s, s', h, _, _, _, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨[], _, _, _, _, _, trivial, WkC.zero _ _ _ _⟩
  | e :: rest, s, s', h, hJ, hw, hE, hH => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, subj, whole⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw
    obtain ⟨fe, W1, PB1, K1, KB1, R1, w1⟩ :=
      wkC_entry hcn hfc hfit h1 hJ hw'.left (hE e (List.mem_cons_self ..)) hH
    have hw1 : WalkPre N s.g ([(⟨e.o, e.sure, subj, fe⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw'.congr rfl
    obtain ⟨L2, W2, PB2, K2, KB2, R2, hR2, w2⟩ := walkEntsC hcn hfc hfit rest s1 s' h2 (hJ.nextC w1)
      (hw1.nextC w1) (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1) (w1.headsNB hH)
    have hw2 : WalkPre N s.g ([(⟨e.o, e.sure, subj, fe⟩ : Req)] ++ L2) := hw1.congr (by
      rw [regsOf_append, regsOf_append, hR2.regsOf])
    exact ⟨_, _, _, _, _, _,
      Reform.cons (q := ⟨e.o, e.sure, subj, whole⟩) (q' := ⟨e.o, e.sure, subj, fe⟩) ⟨rfl, rfl, rfl, trivial⟩ hR2,
      w1.append w2 hw2.apart
        (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_left (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
        (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_right (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
        (fun x hx => ⟨(hJ x hx).1, Nat.lt_of_lt_of_le (hJ x hx).2.1 w1.re_le⟩)
        (fun x hx hs => by have := (w1.wreg x hx).1; have := (hJ x hs).2.1; omega) hw.re⟩

/-- **`+coerce-lazy` whole**: the sure part at the block of the `next`, which hands back the need `ned1` with
the registers it consed and the conses `kon`; then the entries, from `ned1`; and last the conses in front of
the block of the sure need.  The walk is stated on stores where the registers of `ned1` hold the parts of the
subject: the stores behind the conses. -/
theorem walkC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} (hcn : capeNorm less = true)
    (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (h : coerceLazyLS nedF less o laz s = some ((), s')) (hJ : CoJ N nedF s.g)
    (hw : WalkPre N s.g (about subj o laz whole))
    (hp0 : HoonMap.get s.sofp o = none) (hs0 : HoonMap.get s.soft o = none) (hl0 : laxFlat laz.sure.ned = true)
    (hE : ∀ e ∈ laz.ents, EntC s e.o e.sure) (hH : HeadsNB s) :
    ∃ (ned1 : Need) (kon : List Pole) (ga gb : Gen TM) (s3 : GenSf TM) (L' : List Req) (W : Nat → Prop)
      (PB : Nat → Regs → Prop) (K : Nat → List Pole) (KB : Nat → List (Nat × Noun)) (R : Nat → List Rec),
      Reform (fun _ => True) (about subj o laz whole) L' ∧
      KonSem ga gb nedF ned1 kon ∧ s.g.re ≤ ga.re ∧ gb.re ≤ s3.g.re ∧
      WkC N (fun a => Holds ned1 subj a) (fun x => x ∈ flattenNeed ned1) W PB s s3 L' K KB R ∧
      Prep (at1 o kon) s3.g s'.g ∧ s'.soft = s3.soft ∧ s'.sofp = s3.sofp ∧ s'.g.re = s3.g.re := by
  unfold coerceLazyLS at h
  obtain ⟨r, s1, h1, h⟩ := bindS_some h
  obtain ⟨ned1, kon⟩ := r
  try dsimp only at h
  obtain ⟨u2, s3, h2, h3⟩ := bindS_some h
  have h2' : walkEntsS (coerceEntS ned1 less) laz.ents s1 = some ((), s3) := h2
  have h3' : konAdd o kon s3 = some ((), s') := h3
  have hN : N ≤ s.g.re := hw.re
  have hw' : WalkPre N s.g ([(⟨o, laz.sure, subj, whole⟩ : Req)] ++
      laz.ents.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw
  -- the block of the sure need
  obtain ⟨g', hg, e1⟩ := coerceLazyS_block hp0 h1
  obtain ⟨ga, gb, fe, K0, KS, hga, hgb, w, hd0, hJ'⟩ :=
    coerce_gate N nedF less d subj hcn hfc o laz.sure s.g g' (ned1, kon) hg hl0 hJ hw'.left
  have KS' : KonSem ga gb nedF ned1 kon := KS
  have w' : Wk N (fun a => Holds ned1 subj a) (fun _ => False) s.g g' [⟨o, laz.sure, subj, fe⟩] (at1 o K0) := w
  have hcondw := wk_cond_same w' hw.ck
  have hunp : unproxy g'.cond = unproxy s.g.cond := funext fun y => unproxy_congr (hcondw y)
  have hltq : ∀ r ∈ regsOf [(⟨o, laz.sure, subj, fe⟩ : Req)], r < N := fun r hr => hw'.left.lt r hr
  have w1 := WkC.of_ops (P := fun a => Holds ned1 subj a) (Src := fun x => x ∈ flattenNeed ned1)
    (q := ⟨o, laz.sure, subj, fe⟩) (K := at1 o K0) hN w'.prep hcondw w'.nil
    (fun x => by rw [← hunp]; exact w'.sem x) (fun x dd hdd => (wk_dsts w' hcondw hltq x dd hdd).1) hp0 hs0
  rw [e1] at h2'
  have hw1 : WalkPre N s.g ([(⟨o, laz.sure, subj, fe⟩ : Req)] ++
      laz.ents.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw'.congr rfl
  -- the need with the consed registers
  have hJ1 : CoJ N ned1 g' := by
    intro y hy
    rcases KS'.regsB y hy with h | h
    · exact hJ' y h
    · refine ⟨by omega, by omega, ?_⟩
      rw [hcondw y]
      cases hk : HoonMap.get s.g.cond y with
      | none => rfl
      | some e => have := hw.ck y e hk; omega
  -- the entries
  obtain ⟨L2, W2, PB2, K2, KB2, R2, hR2, w2⟩ := walkEntsC hcn hfc (KS'.fit subj hfit) laz.ents
    ⟨g', s.soft, s.sofp⟩ s3 h2' hJ1 (hw1.nextC w1) (fun e' he' => (hE e' he').next w1) (w1.headsNB hH)
  have hw2 : WalkPre N s.g ([(⟨o, laz.sure, subj, fe⟩ : Req)] ++ L2) := hw1.congr (by
    rw [regsOf_append, regsOf_append, hR2.regsOf])
  have wAll := w1.append w2 hw2.apart
    (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_left (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
    (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_right (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
    (fun x hx => ⟨(hJ1 x hx).1, (hJ1 x hx).2.1⟩)
    (fun x hx hs => by
      obtain ⟨hx1, x', hx2⟩ := hx
      have hx3 := (wk_dsts w' hcondw hltq x' x hx2).2
      by_cases hxo : x' = o
      · rw [hxo] at hx3
        have hx4 : x ∈ K0.filterMap Opt.aliasDst := by
          have e : at1 o K0 o = K0 := by unfold at1; rw [ite_eq_left rfl]
          rw [e] at hx3; exact hx3
        have := hd0 x hx4
        rcases KS'.regsB x hs with h | h
        · have := (hJ x h).2.1; omega
        · omega
      · have e : at1 o K0 x' = [] := by unfold at1; rw [ite_eq_right hxo]
        rw [e] at hx3; cases hx3) hN
  -- the conses of the block of the sure need
  have hd3 : s3.g.drop = false := by rw [wAll.drop]; exact hw.drop
  obtain ⟨hpk, hso, hsp, hre⟩ := konAdd_prep h3' hd3
  exact ⟨ned1, kon, ga, gb, s3, _, _, _, _, _, _,
    Reform.cons (q := ⟨o, laz.sure, subj, whole⟩) (q' := ⟨o, laz.sure, subj, fe⟩) ⟨rfl, rfl, rfl, trivial⟩ hR2,
    KS', hga, Nat.le_trans hgb w2.re_le, wAll, hpk, hso, hsp, hre⟩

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
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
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
  have hEs : ∀ e ∈ S.nex.laz.ents, EntC ({ S.s1 with g := S.g2 } : GenSf TM) e.o e.sure := by
    intro e he
    cases hp : HoonMap.get S.s1.sofp e.o with
    | none => exact Or.inl ⟨hp, hblk e he hp, hle e he⟩
    | some sp =>
      have h1 := hok.sofp e.o sp hp
      cases hc' : HoonMap.get S.s1.soft sp.o with
      | none => rw [hc'] at h1; cases h1
      | some c => exact Or.inr ⟨sp, c, hp, hc', R.entNoLax e he sp hp⟩
  have hHd0 : HeadsNB S.s1 := headsNB_of hok.dom
  have hHd : HeadsNB ({ S.s1 with g := S.g2 } : GenSf TM) := hHd0
  obtain ⟨ned1, kon, ga, gb, s3, Lw, W, PB, K0, KB, RR, hRf, KS, hga, hgb, hwk, hpk, hso3, hsp3, hre3⟩ :=
    walkC (N := S.s1.g.re) hcn hfit' hfitN S.coerce hJ hw hno hso hl0 hEs hHd
  have hga' : S.s1.g.re ≤ ga.re := Nat.le_trans hre hga
  have hwre : S.g2.re ≤ s3.g.re := hwk.re_le
  -- the registers of the need with the consed nouns
  have hreg1 : ∀ x ∈ flattenNeed ned1, S.s1.g.re ≤ x := fun x hx => by
    rcases KS.regsB x hx with h | h
    · exact (hreg x h).1
    · omega
  -- the ops in the open code
  have hcond3' : ∀ k, HoonMap.get s3.g.cond k = HoonMap.get S.s1.g.cond k := by
    intro k
    have h3 : HoonMap.get s3.g.cond k = HoonMap.get S.g2.cond k := hwk.cond k
    rw [hcond2] at h3; exact h3
  have hcond3 : ∀ k, HoonMap.get S.s3.g.cond k = HoonMap.get S.s1.g.cond k := by
    intro k
    rw [hpk.cond]; exact hcond3' k
  have hidk : kon.map (renPole (unproxy s3.g.cond)) = kon := map_ren_id (fun p hp' r hr => unproxy_fix (by
    rw [hcond3']
    refine cond_none_of_ge hok ?_
    rcases (KS.regs p hp' r hr).2 with h | h
    · exact (hreg r h).1
    · omega))
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x =
      at1 S.nex.th.there kon x ++ (K0 x).map (renPole (unproxy S.g2.cond)) := ⟨_, fun _ => rfl⟩
  have hkid : ∀ x, (at1 S.nex.th.there kon x).map (renPole (unproxy s3.g.cond)) = at1 S.nex.th.there kon x := by
    intro x
    unfold at1
    split
    · exact hidk
    · rfl
  have hunp : ∀ x, HoonMap.get (unpM S.s3.g) x =
      (HoonMap.get (unpM S.s1.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x
    have hA : HoonMap.get (unpM s3.g) x = (HoonMap.get (unpM S.g2) x).map fun b =>
        ⟨b.par, (K0 x).map (renPole (unproxy S.g2.cond)) ++ b.body, b.fin⟩ := hwk.unpM x
    rw [Prep.unpM hpk x, hA, hkid x, hu2, hKdef x]
    cases HoonMap.get (unpM S.s1.g) x with
    | none => rfl
    | some b => simp [List.append_assoc]
  have hKo : K S.nex.th.there = kon ++ (K0 S.nex.th.there).map (renPole (unproxy S.g2.cond)) := by
    rw [hKdef]; unfold at1; rw [ite_eq_left rfl]
  have hKn : ∀ x, x ≠ S.nex.th.there → K x = (K0 x).map (renPole (unproxy S.g2.cond)) := by
    intro x hx
    have e0x : at1 S.nex.th.there kon x = [] := by unfold at1; rw [ite_eq_right hx]
    rw [hKdef, e0x, List.nil_append]
  have hKe : ∀ x, endsPlain (K x) = true := by
    intro x
    by_cases hx : x = S.nex.th.there
    · rw [hx, hKo]; exact endsPlain_app (hwk.ends _) KS.plain.ends
    · rw [hKn x hx]; exact hwk.ends x
  have hsoft3 : ∀ x, HoonMap.get S.s3.soft x =
      (HoonMap.get S.s1.soft x).map fun e => { e with req := RR x ++ e.req } := fun x => by
    rw [hso3]; exact hwk.soft x
  have hStable : Stable S.s1.g.re (fun a : Regs => Holds ned1 subj a) := by
    intro a a' ha hab
    exact Holds.congr ned1 subj a a' (fun x hx => hab x (hreg1 x hx)) ha
  have hPBst : ∀ x, Stable S.s1.g.re (PB x) := by
    intro x a a' ha hab
    refine hwk.pbF x a a' ha (fun y hy => hab y ?_)
    rcases hy with hy | hy
    · exact hreg1 y hy
    · have h1 : S.g2.re ≤ y := hy.1
      omega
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
  -- what the ops in front of the head of a call leave at the block of its bond
  have hHead : ∀ x, x ≠ S.nex.th.there → ∀ (st' : σ) (tr : Trace) (a' m3 : Regs), Holds ned1 subj a' →
      runOps O gul st' a' tr (K x) = some (Tone.zero (A 0), m3, tr, st') →
      ∀ y e, HoonMap.get S.s1.soft y = some e → e.head = x → PB y m3 := by
    intro x hx st' tr a' m3 hp hr y e he hh
    have a := hwk.head y e he O gul st' tr a' hp
    have a2 : HeadSem O gul st' tr S.s1.g.re W (fun a => Holds ned1 subj a) (PB y) (K x) a' := by
      rw [hKn x hx, ← hh]; exact a
    exact (a2.zero_post hr).2
  have key : RunS (gul := gul) { World.enter O st trace with store := mF } S.s3 (jmp0 S.nex.th.there) [] =
      RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there) Lw := by
    refine RunS_prepKH (s := S.s1) (s' := S.s3) hok hStable K (fun x _ => hKe x) PB hPBst hunp S.nex.th.there hP.th_blk hso
      (World.enter O st trace) mF Lw [] ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [hsoft3 x, hx]; rfl
    · intro x e he J hJ'
      have hxo : x ≠ S.nex.th.there := fun e' => by rw [e', hso] at he; cases he
      obtain ⟨G, hG0, hkb, hcut⟩ := hwk.cut x e he
      have hG0' : pend S.s1 Lw x = some G := hG0
      have hGreg : ∀ y, TReg G y → y ∈ lazyRegs S.nex.laz := fun y hy => by
        obtain ⟨q, hq, hr⟩ := treg_pend hG0' hy; exact hLreg q hq y hr
      have hSt2 : Stable S.s1.g.re (fun m : Regs => Holds ned1 subj m ∧ PB x m) := fun a a' h hab =>
        ⟨hStable a a' h.1 hab, hPBst x a a' h.2 hab⟩
      refine softX_respKRG (KB := KB x) (K := K x) (G := G) (R := RR x) hSt2 O gul he
        (by rw [hsoft3 x, he]; rfl) (fun y _ => unproxy_congr (hcond3 _)) ?hp
        (fun y hy => unproxy_lt hok (hok.soft.req x e he y hy).1)
        (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk)
        (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) ?hpend
        (fun y hy => (hP.regs y (hGreg y hy)).2) ?hR
        (fun q hq => (hkb q hq).imp id (fun h => Nat.le_trans hre h.1)) ?hK
        (fun m hm => hwk.kp x m hm.1 hm.2)
        (fun m y v hm hy => by obtain ⟨z, hz, hy⟩ := hy; exact hwk.rp x z hz y hy m v hm.1 hm.2) ?hGr ?hGp J hJ'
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
          unproxy_fix (by rw [hcond3]; exact cond_none_of_ge hok hr)) hPa.1 hPa.2
        exact ⟨AR, h1, fun y hy => (h2 y hy).imp id (fun h => Nat.le_trans hre h.1), h3⟩
      case hK =>
        intro m hm
        rw [hKn x hxo]
        exact hwk.ksem x e he m hm.1 hm.2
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
    · intro x hxo hxs hxb st' tr a a' hA hp
      have hsem : OpsSem S.s1.g.re (fun a => Holds ned1 subj a) (K x) (Lw.filter (·.o == x)) := by
        rw [hKn x hxo]; exact hwk.sem x hxs (hok.not_label hxb)
      have hE0 : EntryRel O gul S.s1.g.re (fun a => Holds ned1 subj a) (K x) st' tr
          (fills a ((Lw ++ (World.enter O st trace).frames).filter (·.o == x))) a'
          ((([] : List Req) ++ (World.enter O st trace).frames).filter (·.o == x)) := by
        refine entryRel_of_sem hsem O gul st' tr _ [] [] a a' hA (fun y hy => ?_) ?_
        · cases hy; exact hp
        · rw [hfr, List.append_nil]; rfl
      refine hE0.post (fun m2' m3' h1 h2 h4 => ⟨h4, fun y e he hh => ?_⟩)
      have e2 : m2' = a' := by
        have h1' : some a' = some m2' := h1
        exact (Option.some.inj h1').symm
      rw [e2] at h2
      exact hHead x hxo st' tr a' m3' hp h2 y e he hh
    · intro x e he st' tr a a' hA hp hpb
      have hf : Lw.filter (·.o == x) = [] := filter_o_nil (fun q hq e' => by
        rw [← e', hQs q hq] at he; cases he)
      refine entryRel_of_sem (@OpsSem.nil _ _ S.s1.g.re (fun a => Holds ned1 subj a ∧ PB x a)) O gul st' tr _ [] []
        a a' hA (fun y hy => ?_) ?_
      · cases hy; exact ⟨hp, hpb⟩
      · rw [hfr, List.append_nil, hf]; rfl
    · have hsem0 : OpsSem S.s1.g.re (fun a => Holds ned1 subj a)
          ((K0 S.nex.th.there).map (renPole (unproxy S.g2.cond))) (Lw.filter (·.o == S.nex.th.there)) :=
        hwk.sem S.nex.th.there hso hno
      have hsem : OpsSem S.s1.g.re (fun a => Holds S.nedF subj a) (K S.nex.th.there)
          (Lw.filter (·.o == S.nex.th.there)) := by
        rw [hKo]; exact opsSem_kon KS hga' hsem0
      have hE0 : EntryRel O gul S.s1.g.re (fun a => Holds S.nedF subj a) (K S.nex.th.there) st trace
          (fills HoonMap.empty ((Lw ++ (World.enter O st trace).frames).filter (·.o == S.nex.th.there))) mF
          ((([] : List Req) ++ (World.enter O st trace).frames).filter (·.o == S.nex.th.there)) := by
        refine entryRel_of_sem hsem O gul st trace _ [] [] HoonMap.empty mF hAg (fun y hy => ?_) ?_
        · cases hy; exact hHolds
        · rw [hfr, List.append_nil]; rfl
      refine hE0.post (fun m2' m3' h1 h2 _ => ?_)
      have e2 : m2' = mF := by
        have h1' : some mF = some m2' := h1
        exact (Option.some.inj h1').symm
      rw [e2, hKo] at h2
      obtain ⟨M2, r2, f2, H2⟩ := KS.sem O gul st trace subj mF hHolds
      rw [runOps_append_end O gul kon KS.plain.ends, r2] at h2
      refine ⟨hsem0.zero_post H2 h2, fun y e he hh => ?_⟩
      have a := hwk.head y e he O gul st trace M2 H2
      rw [hh] at a
      exact (a.zero_post h2).2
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
