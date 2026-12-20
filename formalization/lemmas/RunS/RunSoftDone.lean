import lemmas.RunS.RunSoftHook
import lemmas.RunS.RunClose
import lemmas.RunS.SoftKeeps
import lemmas.RunS.SoftEmitOld

/-! # `+soft-done`: one call closed on a state with other calls open, and the fold

(Track RN1, twenty-seventh run, Fable 5.2, 2026-12-17.)

1. `Reach`, `Before`: the label sets `Aft` and `Bef` of the laws of kinds 0 and 2, as the fold instantiates them.
2. `CallOK need s o e`: debt D25 as ONE structure, the premises of the four one-call laws (`soft_emit_notry`,
   `soft_emit_free1S`, `soft_emit_free0S`, `soft_emit_meanS`) in the forms the laws take; `RqOK s rq`: what the
   laws ask of the requests; `StartOK s o e j`: what they ask of the start jump.
3. `soft_emit_one`: the common conclusion of the four laws at the hooks of the state and of the hybrid state
   behind `softEmit` (`hyb s o g'`: the code so far, `soft` without the call, the same `sofp`).

Every field of `CallOK`, `RqOK`, `StartOK` is executed with 0 false behind `softRecord` and at every hybrid state
of the fold (harness H47, rows `r*` and `h*`; H48 for the fields in the exact forms here). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The label sets -/

/-- The block `x` is reached from the block `a` in the open code: by the jumps of the terminators and, from the
block of the bond of an open call that is no tail call, by its `out` (the soft jump). -/
inductive Reach (s : GenSf TM) (a : Nat) : Nat → Prop
  | refl : Reach s a a
  | jmp {x : Nat} {b : Blob} {j : Jmp} : Reach s a x → HoonMap.get (unpM s.g) x = some b → j ∈ Opt.getJmps b.fin →
      Reach s a j.there
  | soft {x : Nat} {c : SoftCall} : Reach s a x → HoonMap.get s.soft x = some c → c.kin ≠ 1 → Reach s a c.out

/-- The block `t` is reached from the block `x` without passing the block `o` (the edges of `Reach`). -/
inductive Before (s : GenSf TM) (o t : Nat) : Nat → Prop
  | refl : Before s o t t
  | jmp {x : Nat} {b : Blob} {j : Jmp} : x ≠ o → HoonMap.get (unpM s.g) x = some b → j ∈ Opt.getJmps b.fin →
      Before s o t j.there → Before s o t x
  | soft {x : Nat} {c : SoftCall} : x ≠ o → HoonMap.get s.soft x = some c → c.kin ≠ 1 → Before s o t c.out →
      Before s o t x

/-! ## 2. Debt D25 as one structure -/

/-- What the laws ask of a call of kind 0 with a recorded request, beyond `CallOK`: (PLAIN), (PRO-NOPROXY),
`ePlainNoBond`, and over `Aft` = `Reach s e.out`: `AftApart`, (LIVE), and (SRC-LIVE) / (NED-LIVE) / (PRO-LIVE)
of the open calls with a bond in `Aft`. -/
structure K0OK (s : GenSf TM) (o : Nat) (e : SoftCall) : Prop where
  plain : HoonMap.get s.g.blocks e.plain =
    some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩
  proNP : HoonMap.get s.g.cond e.pro = none
  plainNB : HoonMap.get s.soft e.plain = none
  aftN : ∀ x, Reach s e.out x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain ∧ x ≠ o
  live : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x b, Reach s e.out x → HoonMap.get (unpM s.g) x = some b →
    (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
      ∀ r ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r
  hooks : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x e', Reach s e.out x → HoonMap.get s.soft x = some e' →
    (∀ q ∈ e'.req, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1)) ∧
    (∀ r ∈ flattenNeed e'.ned, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
    (e'.kin = 0 → FailD s e (bO.body.map (renPole (unproxy s.g.cond))) e'.pro)

/-- What the laws ask of a deferred `%mean` (kind 2) with a recorded request, beyond `CallOK`: (PLAIN), (EPIL)
with `eEpil2Apart`, `ePlainNoBond`, `ePlainPred`, and over `Aft`: `AftApart`, (LIVE2) with the epilogue left
out, `eEpiFinD`, and the three live premises of the hooks. -/
structure K2OK (s : GenSf TM) (o : Nat) (e : SoftCall) (epil : Nat) (body : Noun) : Prop where
  aux : e.aux = some (epil, body)
  plain : ∃ pla, HoonMap.get s.g.blocks e.plain = some pla ∧ pla.fin = Termin.hop (jmp0 e.out)
  epi : ∃ epi, HoonMap.get s.g.blocks epil = some epi ∧
    (∃ p, epi.body = [p] ∧ ((∃ a v ff, p = Pole.hme a v ff) ∨ ∃ n ff, p = Pole.hce n ff)) ∧
    ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ y ∈ Opt.finRegs (renFin (unproxy s.g.cond) epi.fin),
      FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y
  epiN : epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o
  epiNB : HoonMap.get s.soft epil = none
  plainNB : HoonMap.get s.soft e.plain = none
  plainPred : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.plain → x = e.last
  outP : ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.plain
  aftN : ∀ x, Reach s e.out x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain ∧ x ≠ o
  live : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x b, Reach s e.out x → x ≠ epil →
    HoonMap.get (unpM s.g) x = some b →
    (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
      ∀ r ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r
  hooks : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x e', Reach s e.out x → HoonMap.get s.soft x = some e' →
    (∀ q ∈ e'.req, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1)) ∧
    (∀ r ∈ flattenNeed e'.ned, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
    (e'.kin = 0 → FailD s e (bO.body.map (renPole (unproxy s.g.cond))) e'.pro)

/-- **Debt D25 at one open call**: the premises of the four one-call laws of `+soft-emit` that are no clause of
`StOK`, in the forms the laws take.  (F): `req` (`ReqOK`), `nedNP` (NED-NOPROXY), and with the cuts `free`
((FREE-YES), the `dfn` form), `cover` ((COVER)), `apart` ((TOPS-APART)).  (S): `kin` (`eKin012`), `lastPred`
((LAST-PRED)), `bond` ((BOND-PURE), (REQ-NODEF), (SRC-BOND), of a call with a recorded request), and per kind `k0`, `k2`.  `env`: the record of a
call against the needs of the callees (`SoftEnvOK`, row `stEnvCall`).  `outL`: no open call goes on at `last`. -/
structure CallOK (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (e : SoftCall) : Prop where
  req : ReqOK s e
  kin : e.kin ≤ 2
  env : e.kin ≠ 2 → need e.b = some (needToOrd e.ned)
  lastPred : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o
  nedNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1
  outL : ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.last
  bond : e.req ≠ [] → ∀ bO, HoonMap.get s.g.blocks o = some bO →
    (∀ p ∈ bO.body, pureOp p = true) ∧
    (∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst) ∧
    (∀ q ∈ e.req, unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
  tries : ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
    softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1) →
    softTriesP topsC ≠ [] →
    (∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2) ∧
    coverAt ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true ∧
    (∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
  k0 : e.kin = 0 → e.req ≠ [] → K0OK s o e
  k2 : e.kin = 2 → e.req ≠ [] → ∃ epil body, K2OK s o e epil body

/-- What the laws ask of the requests of a run: none at a soft label (so none is left behind `softRecord`), all
below `bo-gen`, none at the block of a bond, at `last` or at `plain` of an open call, and the needs name registers
below `re-gen` (`hrqN`).  Rows `rRqFree`, `rRqN`, `hRqFree`, `hRqN` of H47. -/
structure RqOK (s : GenSf TM) (rq : List Req) : Prop where
  lt : ∀ q ∈ rq, q.o < s.g.bo
  regs : ∀ q ∈ rq, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re
  free : ∀ q ∈ rq, ∀ o e, HoonMap.get s.soft o = some e → q.o ≠ o ∧ q.o ≠ e.last ∧ q.o ≠ e.plain

/-- What the laws ask of the start jump of a run: it is not the block of the bond nor `last`, its arguments are
below `re-gen`, and for a deferred `%mean` it is not `plain` and the epilogue is not reached from it without
passing the block of the bond ((EPI-DOM), row `eEpiDom`). -/
structure StartOK (s : GenSf TM) (o : Nat) (e : SoftCall) (j : Jmp) : Prop where
  bond : j.there ≠ o
  last : j.there ≠ e.last
  args : ∀ r ∈ j.args.filterMap id, r < s.g.re
  dom : e.kin = 2 → ∀ epil body, e.aux = some (epil, body) → ¬ Before s o epil j.there ∧ j.there ≠ e.plain

/-- **The hybrid state behind one `softEmit`**: the code so far, `soft` without the call closed, the same
`sofp`. -/
def hyb (s : GenSf TM) (o : Nat) (g' : Gen TM) : GenSf TM := ⟨g', HoonMap.del s.soft o, s.sofp⟩

theorem hyb_soft (s : GenSf TM) (o : Nat) (g' : Gen TM) (x : Nat) :
    HoonMap.get (hyb s o g').soft x = if x = o then none else HoonMap.get s.soft x := HoonMap.get_del _ _ _

/-! ## 3. The hooks of a state and of a state with the same `cond.gen` and `sofp.gen` -/

theorem takenAt_same {s : GenSf TM} {g' : Gen TM} {sf : TM SoftCall} (hc : g'.cond = s.g.cond)
    (rq : List Req) (o : Nat) (e : SoftCall) (m : Regs) :
    takenAt ⟨g', sf, s.sofp⟩ rq o e m = takenAt s rq o e m := by
  unfold takenAt
  rw [show (⟨g', sf, s.sofp⟩ : GenSf TM).g.cond = s.g.cond from hc]
  rfl

/-- The hooks of two states with the same `cond.gen` and `sofp.gen` do the same at a block where the two have
the same call, or none. -/
theorem softX_same (O : Oracle σ) (scry : Noun) {s : GenSf TM} {g' : Gen TM} {sf : TM SoftCall}
    (hc : g'.cond = s.g.cond) (rq : List Req) {x : Nat} (hx : HoonMap.get sf x = HoonMap.get s.soft x) :
    Hook.Same (softX O scry ⟨g', sf, s.sofp⟩ rq) (softX O scry s rq) x := by
  constructor
  · intro m
    show (match HoonMap.get sf x with
      | Option.none => some (some m)
      | some e => softFill ⟨g', sf, s.sofp⟩ rq x e m) = (match HoonMap.get s.soft x with
      | Option.none => some (some m)
      | some e => softFill s rq x e m)
    rw [hx]
    cases HoonMap.get s.soft x with
    | none => rfl
    | some e =>
      show softFill ⟨g', sf, s.sofp⟩ rq x e m = softFill s rq x e m
      unfold softFill
      rw [takenAt_same hc]
  · intro st m tr
    show (match HoonMap.get sf x with
      | Option.none => some Option.none
      | some e => softJump O scry ⟨g', sf, s.sofp⟩ rq x e st m tr) = (match HoonMap.get s.soft x with
      | Option.none => some Option.none
      | some e => softJump O scry s rq x e st m tr)
    rw [hx]
    cases HoonMap.get s.soft x with
    | none => rfl
    | some e =>
      show softJump O scry ⟨g', sf, s.sofp⟩ rq x e st m tr = softJump O scry s rq x e st m tr
      unfold softJump
      rw [takenAt_same hc]

theorem Hook.Keep.same {f : Nat} {X X' : Hook σ} {o : Nat} (h : X.Keep f o) (hs : Hook.Same X' X o) :
    X'.Keep f o :=
  ⟨fun a a' e => h.fill a a' (by rw [← hs.1 a]; exact e),
   fun st a tr st2 a2 tr2 j2 e => h.jump st a tr st2 a2 tr2 j2 (by rw [← hs.2 st a tr]; exact e)⟩

/-- `HookOK` between the hooks of a state without soft labels and of the hybrid state behind one `softEmit`,
on a set of blocks that does not hold the block of the bond and is closed under the soft jumps. -/
theorem hookOK_hyb {s : GenSf TM} (hok : StOK s) (hnl : ∀ l, HoonMap.get s.sofp l = none) (O : Oracle σ)
    (scry : Noun) {o : Nat} {g' : Gen TM} (hc : g'.cond = s.g.cond) (rq : List Req) (C : Nat → Prop)
    (hCo : ∀ x, C x → x ≠ o)
    (hC : ∀ x e, C x → HoonMap.get s.soft x = some e → e.kin ≠ 1 → C e.out) (x : Nat) (hx : C x) :
    HookOK s.g.re (fun _ => True) C (fun _ => []) (softX O scry s rq) (softX O scry (hyb s o g') rq) x :=
  hookOK_of (s' := hyb s o g') (rq := rq) (rq' := rq) hok (Nat.le_refl _) (Stable.true _) C (fun _ => []) O scry
    (fun y hy => by rw [hyb_soft, if_neg (hCo y hy)])
    (fun k _ => by show HoonMap.get g'.cond k = _; rw [hc])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun q hq => by
      have := (List.mem_filter.1 hq).2
      rw [hnl] at this; cases this)
    hC x hx

/-- The cuts of a call with no recorded request hand on nothing. -/
theorem cuts_nil {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {g : Gen TM}
    {r : (List Pole × List (Nat × Nat × Need)) × Gen TM}
    (h : softCutsM axs sur k [] [] [] ([], []) g = some r) : r.1.2 = [] := by
  unfold softCutsM at h
  have h' : some ((([], []) : List Pole × List (Nat × Nat × Need)), g) = some r := h
  cases h'; rfl

/-- `+soft-emit` that does not crash on a call with a recorded request has made the cuts. -/
theorem softEmit_cuts {o : Nat} {e : SoftCall} {g g' : Gen TM} (hE : softEmit o e g = some ((), g'))
    (hr : e.req ≠ []) : ∃ axs opsC topsC g1, softAxes e.ned 1 [] = some axs ∧
      softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g = some ((opsC, topsC), g1) := by
  unfold softEmit at hE
  rw [if_neg hr] at hE
  cases hax : softAxes e.ned 1 [] with
  | none => rw [hax] at hE; cases hE
  | some axs =>
    rw [hax] at hE
    obtain ⟨⟨opsC, topsC⟩, g1, e1, _⟩ := bindC_some hE
    exact ⟨axs, opsC, topsC, g1, rfl, e1⟩

/-- **One call closed, the others open**, the statement: a result of the open code of `s` from a start jump
that is `StartOK` is a result of the code `g'` with the other calls open (the hybrid state), up to the content
of mean frames. -/
def OneOK (O : Oracle σ) (scry : Noun) (rq : List Req) (s : GenSf TM) (o : Nat) (e : SoftCall) (g' : Gen TM) :
    Prop :=
  ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
    runSoft O (unpM s.g) (softX O scry s rq) rq scry st m tr j = some r → StartOK s o e j →
      ∃ r', runSoft O (unpM g') (softX O scry (hyb s o g') rq) rq scry st m tr j = some r' ∧
        blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2

set_option maxHeartbeats 1600000 in
/-- **One call closed, the others open**: the common conclusion of the four one-call laws of `+soft-emit`, at
the hooks of the state `s` (no soft label left) and of the hybrid state behind `softEmit`.  A result of the open
code of `s` from a start jump that is `StartOK` is a result of the code behind `softEmit` with the other calls
open, up to the content of mean frames.  Under `StOK s` and `CallOK` of the call (debt D25).

The round of 2026-12-20: the four one-call laws are proved of the text of `+soft-emit` before the round
(`softEmitO`, `lemmas/RunS/SoftEmitOld.lean`).  Where the text of the round gives the code of the text before
it, they are the proof; where it gives another code (a walk of `+soft-walk-emit` in front of the block of the
fall) the conclusion is the hypothesis `hW` (debt (WALK-LAW)). -/
theorem soft_emit_one {need : Bell → Option NeedOrd} {s : GenSf TM} (hok : StOK s)
    (hnl : ∀ l, HoonMap.get s.sofp l = none) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hC : CallOK need s o e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g'))
    (O : Oracle σ) (scry : Noun) (hB : OracleBlind O need) (rq : List Req) (hrq : RqOK s rq)
    (hW : softEmitO o e s.g ≠ some ((), g') → OneOK O scry rq s o e g') : OneOK O scry rq s o e g' := by
  intro st m tr j r hrun hS
  by_cases hO : softEmitO o e s.g = some ((), g')
  case neg => exact hW hO st m tr j r hrun hS
  have hc : g'.cond = s.g.cond := (softEmit_keeps o e s.g () g' hE).1
  have sh := hok.dom.shape o e he
  obtain ⟨bH, hbH, hpH, hfH⟩ := sh.head
  obtain ⟨bO, hbO, hpO, hfO⟩ := sh.bond
  have hsh : HoonMap.get s.soft e.head = none :=
    (hok.dom.pred e.head bH hbH o (by rw [hfH]; simp [finTargets, jmp0]) e he).2
  have hsl : HoonMap.get s.soft e.last = none := by
    cases hl : HoonMap.get s.soft e.last with
    | none => rfl
    | some c =>
      have := (hok.dom.pred o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0]) c hl).2
      rw [he] at this; cases this
  have hin : ∀ x, HoonMap.get s.soft x = none → (softX O scry s rq).Inert x := fun x h => softX_inert h
  have hin' : ∀ x, (HoonMap.get s.soft x = none ∨ x = o) → (softX O scry (hyb s o g') rq).Inert x := fun x h =>
    softX_inert (by
      rw [hyb_soft]
      by_cases hx : x = o
      · rw [if_pos hx]
      · rw [if_neg hx]; exact h.resolve_right hx)
  have hp : rq.filter (atBond s o) = [] := List.filter_eq_nil_iff.2 fun q _ => by
    unfold atBond; rw [hnl]; simp
  have hrqo : rq.filter (·.o == o) = [] := List.filter_eq_nil_iff.2 fun q hq => by
    simpa using (hrq.free q hq o e he).1
  have hrql : rq.filter (·.o == e.last) = [] := List.filter_eq_nil_iff.2 fun q hq => by
    simpa using (hrq.free q hq o e he).2.1
  have hrqp : rq.filter (·.o == e.plain) = [] := List.filter_eq_nil_iff.2 fun q hq => by
    simpa using (hrq.free q hq o e he).2.2
  have hXn : ∀ y, s.g.bo ≤ y → (softX O scry (hyb s o g') rq).Inert y ∧ rq.filter (·.o == y) = [] := fun y hy =>
    ⟨hin' y (Or.inl (hok.soft_none hy)), List.filter_eq_nil_iff.2 fun q hq => by
      have := hrq.lt q hq
      simp only [beq_iff_eq]; omega⟩
  have hXo : Hook.Same (softX O scry s rq) (softX O scry s rq) o := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  have hout : ∀ x e', HoonMap.get s.soft x = some e' → e'.kin ≠ 1 → e'.out ≠ o := fun x e' hx hk eq => by
    have := hok.dom.out x e' hx hk
    rw [eq, he] at this; cases this
  -- the hooks before the bond, for the kinds without a set `Bef`
  have hX1 : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => [])
      (softX O scry s rq) (softX O scry (hyb s o g') rq) x := fun x hx => by
    by_cases hxl : x = e.last
    · rw [hxl]; exact Or.inl ⟨hin _ hsl, hin' _ (Or.inl hsl)⟩
    · exact hookOK_hyb hok hnl O scry hc rq _ (fun y hy => hy.1)
        (fun y e' _ hy hk => ⟨hout y e' hy hk, hC.outL y e' hy hk⟩) x ⟨hx, hxl⟩
  -- no try: the cuts hand on no cell, or no request is recorded
  have notry : (∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
      softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1) →
      softTriesP topsC = []) → ∃ r', runSoft O (unpM g') (softX O scry (hyb s o g') rq) rq scry st m tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := fun hnt => by
    obtain ⟨r', h1, h2⟩ := soft_emit_notry hok he hC.req hO hnt O scry _ _ rq hp hrqo hXo
      (fun x hx => hookOK_hyb hok hnl O scry hc rq _ (fun y hy => hy)
        (fun y e' _ hy hk => hout y e' hy hk) x hx)
      (hin _ hsh) (hin' _ (Or.inl hsh)) (hin' _ (Or.inr rfl)) st m tr j r hrun m ⟨hS.bond, hS.args⟩
      (Agree.refl _ _)
    exact ⟨r', h1, by rw [h2], by rw [h2]⟩
  by_cases hreq : e.req = []
  · refine notry (fun axs opsC topsC g1 _ hcu => ?_)
    rw [hreq] at hcu
    have := cuts_nil hcu
    simp only at this
    rw [this]; rfl
  obtain ⟨axs, opsC, topsC, g1, hax, hcu⟩ := softEmit_cuts hE hreq
  have hBond := hC.bond hreq bO hbO
  by_cases hnt : softTriesP topsC = []
  · refine notry (fun axs' opsC' topsC' g1' hax' hcu' => ?_)
    rw [hax] at hax'; cases hax'
    rw [hcu] at hcu'; cases hcu'
    exact hnt
  obtain ⟨hFY, hCov, hAp⟩ := hC.tries axs opsC topsC g1 hax hcu hnt
  have hk3 : e.kin = 1 ∨ e.kin = 0 ∨ e.kin = 2 := by have := hC.kin; omega
  rcases hk3 with hk | hk | hk
  · -- a tail call
    exact soft_emit_free1S hok he hC.req hO hk hax hcu hnt hbO (hFY bO hbO) hBond.1 hBond.2.1 hCov hAp O scry need hB
      (hC.env (by omega)) _ _ rq hp hrqo hXo hX1 (hin _ hsh) (hin' _ (Or.inl hsh)) (hin' _ (Or.inr rfl))
      (hin _ hsl) (hin' _ (Or.inl hsl)) hrql hXn hC.lastPred hBond.2.2 hC.nedNP st m tr j r hrun m
      ⟨hS.bond, hS.last, hS.args⟩ (Agree.refl _ _)
  · -- a call
    have K := hC.k0 hk hreq
    have hXD : ∀ x, Reach s e.out x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
        (fun j' => Reach s e.out j'.there ∧ j'.args = []) (softX O scry s rq) (softX O scry (hyb s o g') rq) x :=
      fun x hx => by
        cases hsx : HoonMap.get s.soft x with
        | none => exact Hook.RespD.inert (hin _ hsx) (hin' _ (Or.inl hsx))
        | some e' =>
          obtain ⟨h1, h2, h3⟩ := K.hooks bO hbO x e' hx hsx
          exact softX_respD (s' := hyb s o g') (rq := rq) (rq' := rq) O scry hsx
            (by rw [hyb_soft, if_neg (K.aftN x hx).2.2.2]; exact hsx)
            (fun q _ => by show unproxy g'.cond q.1 = _; rw [hc]) rfl h1 h2 h3 _
            (fun hk' => ⟨Reach.soft hx hsx hk', rfl⟩)
    exact soft_emit_free0S hok he hC.req hO hk hax hcu hnt hbO K.plain (hFY bO hbO) K.proNP hBond.1 hBond.2.1 hCov
      hAp O scry need hB (hC.env (by omega)) _ _ rq hp hrqo hXo hX1 (hin _ hsh) (hin' _ (Or.inl hsh))
      (hin' _ (Or.inr rfl)) (hin _ hsl) (hin' _ (Or.inl hsl)) hrql (hin _ K.plainNB) (hin' _ (Or.inl K.plainNB))
      hrqp hXn hC.lastPred hBond.2.2 hC.nedNP (Reach s e.out) Reach.refl
      (fun x hx => ⟨(K.aftN x hx).1, (K.aftN x hx).2.1, (K.aftN x hx).2.2.1⟩)
      (fun x b hx hb j' hj' => Reach.jmp hx hb hj') (K.live bO hbO) hXD st m tr j r hrun m
      ⟨hS.bond, hS.last, hS.args⟩ (Agree.refl _ _)
  · -- a deferred `%mean`
    obtain ⟨epil, body, K⟩ := hC.k2 hk hreq
    obtain ⟨pla, hbP, hfP⟩ := K.plain
    obtain ⟨epi, hbE, hEp, hLE⟩ := K.epi
    have hXD : ∀ x, Reach s e.out x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
        (fun j' => Reach s e.out j'.there ∧ j'.args = []) (softX O scry s rq) (softX O scry (hyb s o g') rq) x :=
      fun x hx => by
        cases hsx : HoonMap.get s.soft x with
        | none => exact Hook.RespD.inert (hin _ hsx) (hin' _ (Or.inl hsx))
        | some e' =>
          obtain ⟨h1, h2, h3⟩ := K.hooks bO hbO x e' hx hsx
          exact softX_respD (s' := hyb s o g') (rq := rq) (rq' := rq) O scry hsx
            (by rw [hyb_soft, if_neg (K.aftN x hx).2.2.2]; exact hsx)
            (fun q _ => by show unproxy g'.cond q.1 = _; rw [hc]) rfl h1 h2 h3 _
            (fun hk' => ⟨Reach.soft hx hsx hk', rfl⟩)
    let Bef : Nat → Prop := fun x => ¬ Before s o epil x ∧ x ≠ o ∧ x ≠ e.last ∧ x ≠ e.plain
    have hBn : ∀ x, Bef x → x ≠ e.plain ∧ x ≠ epil := fun x hx =>
      ⟨hx.2.2.2, fun eq => hx.1 (eq ▸ Before.refl)⟩
    have hBj : ∀ x b, Bef x → x ≠ e.head → HoonMap.get (unpM s.g) x = some b →
        ∀ j' ∈ Opt.getJmps b.fin, Bef j'.there := fun x b hx hxh hb j' hj' =>
      ⟨fun hb' => hx.1 (Before.jmp hx.2.1 hb hj' hb'),
       fun eq => hxh ((hok.dom.predU x b hb j' hj' e (by rw [eq]; exact he)).1).symm,
       fun eq => hx.2.1 (hC.lastPred x b hb j' hj' eq),
       fun eq => hx.2.2.1 (K.plainPred x b hb j' hj' eq)⟩
    have hX2 : ∀ x, Bef x → x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last ∧ Bef y)
        (fun _ => []) (softX O scry s rq) (softX O scry (hyb s o g') rq) x := fun x hx hxo =>
      hookOK_hyb hok hnl O scry hc rq _ (fun y hy => hy.1)
        (fun y e' hy hsy hk' => ⟨hout y e' hsy hk', hC.outL y e' hsy hk',
          fun hb' => hy.2.2.1 (Before.soft hy.1 hsy hk' hb'), hout y e' hsy hk', hC.outL y e' hsy hk',
          K.outP y e' hsy hk'⟩) x ⟨hxo, hx.2.2.1, hx⟩
    have hD := hS.dom hk epil body K.aux
    exact soft_emit_meanS hok he hC.req hO hk hax hcu hnt hbO hbP hfP K.aux hbE hEp K.epiN (hFY bO hbO) hC.nedNP
      hBond.1 hBond.2.1 hCov hAp O scry need hB _ _ rq hp hrqo hXo Bef (Reach s e.out) hBn hBj hX2
      (hin _ hsh) (hin' _ (Or.inl hsh)) (hin' _ (Or.inr rfl)) (hin _ hsl) (hin' _ (Or.inl hsl)) hrql
      (hin _ K.plainNB) (hin' _ (Or.inl K.plainNB)) hrqp (hin _ K.epiNB) (hin' _ (Or.inl K.epiNB)) hXn
      hC.lastPred hBond.2.2 Reach.refl
      (fun x hx => ⟨(K.aftN x hx).1, (K.aftN x hx).2.1, (K.aftN x hx).2.2.1⟩)
      (fun x b hx hb j' hj' => Reach.jmp hx hb hj') (K.live bO hbO) (hLE bO hbO) hXD
      (fun x _ => softX_blur hB scry _ rq x)
      (fun x hx y hy => (softX_keep hok O scry hrq.regs x y hy).same
        (softX_same O scry hc rq (by rw [HoonMap.get_del, if_neg (K.aftN x hx).2.2.2])))
      hrq.regs st m tr j r hrun m ⟨hS.bond, hS.last, ⟨hD.1, hS.bond, hS.last, hD.2⟩, hS.args⟩ (Agree.refl _ _)

/-! ## 4. The fold of `+soft-done` over the hybrid states (phases II and III) -/

/-- **`CallOK` at every hybrid state of the fold** over the list `l` of the calls still open, from the state
`s`: the state is `StOK`, the call closed next is `CallOK`, the requests are `RqOK`, the start jump is
`StartOK`, and so on behind `softEmit`.  Executed with 0 false: rows `r*` (the recorded state) and `h*` (the
hybrid states) of H47 / H48. -/
def HybOK (need : Bell → Option NeedOrd) (rq : List Req) (t : Jmp) : GenSf TM → List (Nat × SoftCall) → Prop
  | _, [] => True
  | s, (o, e) :: rest => StOK s ∧ CallOK need s o e ∧ RqOK s rq ∧ StartOK s o e t ∧
      ∀ g', softEmit o e s.g = some ((), g') → HybOK need rq t (hyb s o g') rest

/-- **(WALK-LAW) at every hybrid state of the fold** over the list `l` of the calls still open, from the state
`s`: where `softEmit` of the call closed next gives another code than the text before the round of 2026-12-20
(`softEmitO`), that is where a walk of `+soft-walk-emit` is emitted in front of the block of the fall, the call
is closed as `OneOK` says.  NOT proved (a law of the code of the round; debt (WALK-LAW)); executed with 0 false:
rows `eSubjEq`, `eFreeEq`, `nEmitVar`, `nEmitVarTaken` of H63. -/
def WalkOK (O : Oracle σ) (scry : Noun) (rq : List Req) : GenSf TM → List (Nat × SoftCall) → Prop
  | _, [] => True
  | s, (o, e) :: rest => ∀ g', softEmit o e s.g = some ((), g') →
      (softEmitO o e s.g ≠ some ((), g') → OneOK O scry rq s o e g') ∧ WalkOK O scry rq (hyb s o g') rest

/-- With no call open the hooks of a state do nothing. -/
theorem softX_idle (O : Oracle σ) (scry : Noun) {s : GenSf TM} (rq : List Req)
    (h : ∀ x, HoonMap.get s.soft x = none) : softX O scry s rq = Hook.idle := by
  unfold softX Hook.idle
  congr 1
  · funext o m; rw [h o]
  · funext o st m tr; rw [h o]

/-- **The fold of `+soft-done` (phases II and III)**: from a state without soft labels whose open calls are the
list `l`, each once; a result of the open code with the calls open is a result of the code that `softDoneL
softEmit l` leaves, run plainly, up to the content of mean frames.  Under `HybOK`. -/
theorem softDoneL_run {need : Bell → Option NeedOrd} (O : Oracle σ) (scry : Noun) (hB : OracleBlind O need)
    (rq : List Req) (t : Jmp) : ∀ (l : List (Nat × SoftCall)) (s : GenSf TM) (gF : Gen TM),
      (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
      (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → HybOK need rq t s l → WalkOK O scry rq s l →
      softDoneL softEmit l s.g = some ((), gF) →
      ∀ (st : σ) (m : Regs) (tr : Trace) (r : Tone × σ),
        runSoft O (unpM s.g) (softX O scry s rq) rq scry st m tr t = some r →
        ∃ r', runFrom O (unpM gF) rq scry st m tr t = some r' ∧ blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  intro l
  induction l with
  | nil =>
    intro s gF _ _ hmem _ _ hD st m tr r hrun
    have hD' : some ((), s.g) = some ((), gF) := hD
    cases hD'
    have hnone : ∀ x, HoonMap.get s.soft x = none := fun x => by
      cases hx : HoonMap.get s.soft x with
      | none => rfl
      | some e => exact absurd ((hmem x e).1 hx) (by simp)
    rw [softX_idle O scry rq hnone, runSoft_idle] at hrun
    exact ⟨r, hrun, rfl, rfl⟩
  | cons a rest ih =>
    intro s gF hnl hnd hmem hH hWk hD st m tr r hrun
    obtain ⟨o, e⟩ := a
    obtain ⟨hok, hC, hrq, hS, hnext⟩ := hH
    have hD' : (softEmit o e >>= fun _ => softDoneL softEmit rest) s.g = some ((), gF) := hD
    obtain ⟨u, g', e1, e2⟩ := bindC_some hD'
    cases u
    have he : HoonMap.get s.soft o = some e := (hmem o e).2 List.mem_cons_self
    obtain ⟨hw1, hwn⟩ := hWk g' e1
    obtain ⟨r1, hr1, hb1, hs1⟩ := soft_emit_one hok hnl he hC e1 O scry hB rq hrq hw1 st m tr t r hrun hS
    have hnd' : (rest.map (·.1)).Nodup ∧ o ∉ rest.map (·.1) := by
      have := List.nodup_cons.1 (by simpa using hnd : (o :: rest.map (·.1)).Nodup)
      exact ⟨this.2, this.1⟩
    obtain ⟨r', hr', hb', hs'⟩ := ih (hyb s o g') gF hnl hnd'.1
      (fun x e' => by
        rw [hyb_soft]
        by_cases hx : x = o
        · rw [if_pos hx]
          constructor
          · intro h; cases h
          · intro h; exact absurd (List.mem_map.2 ⟨(x, e'), h, hx⟩) hnd'.2
        · rw [if_neg hx, hmem x e']
          constructor
          · intro h
            rcases List.mem_cons.1 h with h | h
            · exact absurd (congrArg Prod.fst h) hx
            · exact h
          · intro h; exact List.mem_cons_of_mem _ h)
      (hnext g' e1) hwn e2 st m tr r1 hr1
    exact ⟨r', hr', hb1.trans hb', hs1.trans hs'⟩

/-! ## 5. `soft_done`: (SOFT-EMIT) in the direction open => closed -/

/-- The hooks of a state do not read `sofp.gen` when no request is at a soft label. -/
theorem softX_strip (O : Oracle σ) (scry : Noun) (s : GenSf TM) {rq : List Req}
    (h : ∀ q ∈ rq, HoonMap.get s.sofp q.o = none) :
    softX O scry s rq = softX O scry ⟨s.g, s.soft, HoonMap.empty⟩ rq := by
  have ht : ∀ o e m, takenAt s rq o e m = takenAt ⟨s.g, s.soft, HoonMap.empty⟩ rq o e m := by
    intro o e m
    unfold takenAt
    have h1 : rq.filter (atBond s o) = [] := List.filter_eq_nil_iff.2 fun q hq => by
      unfold atBond; rw [h q hq]; simp
    have h2 : rq.filter (atBond (⟨s.g, s.soft, HoonMap.empty⟩ : GenSf TM) o) = [] :=
      List.filter_eq_nil_iff.2 fun q _ => by
        unfold atBond
        rw [show HoonMap.get (⟨s.g, s.soft, HoonMap.empty⟩ : GenSf TM).sofp q.o = none from HoonMap.get_empty _]
        simp
    rw [h1, h2]; rfl
  unfold softX
  congr 1
  · funext o m
    cases HoonMap.get s.soft o with
    | none => rfl
    | some e => show softFill s rq o e m = softFill ⟨s.g, s.soft, HoonMap.empty⟩ rq o e m; unfold softFill; rw [ht]
  · funext o st m tr
    cases HoonMap.get s.soft o with
    | none => rfl
    | some e =>
      show softJump O scry s rq o e st m tr = softJump O scry ⟨s.g, s.soft, HoonMap.empty⟩ rq o e st m tr
      unfold softJump; rw [ht]

/-- **Phase I of the fold, `softRecord`** (NOT proved here; executed, row `recRun` of H48): the state behind
`softRecord` runs, with its calls open and under the requests left, as the state before it under all the
requests; and no request left is at a soft label. -/
def RecordLaw (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) : Prop :=
  ∀ sR rq1 store1, softRecord (rq ++ w.frames) s w.store [] = some (sR, rq1, store1) →
    (∀ q ∈ rq1, HoonMap.get sR.sofp q.o = none) ∧
    ∀ r, runSoft w.O (unpM s.g) (softX w.O (A 0) s (rq ++ w.frames)) (rq ++ w.frames) (A 0) w.st w.store w.trace
        t = some r →
      runSoft w.O (unpM sR.g) (softX w.O (A 0) sR rq1) rq1 (A 0) w.st store1 w.trace t = some r

/-- **`CallOK` at every hybrid state of `+soft-done`** on the state `s` under the requests `rq`: `HybOK` from
the state behind `softRecord`, its soft labels forgotten, over `~(tap by soft.gen)`. -/
def DoneOK (need : Bell → Option NeedOrd) (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) : Prop :=
  ∀ sR rq1 store1, softRecord (rq ++ w.frames) s w.store [] = some (sR, rq1, store1) →
    HybOK need rq1 t ⟨sR.g, sR.soft, HoonMap.empty⟩ (TreapMap.tap sR.soft)

/-- **(WALK-LAW) of `+soft-done`** on the state `s` under the requests `rq`: `WalkOK` from the state behind
`softRecord`, its soft labels forgotten, over `~(tap by soft.gen)`, at the oracle of the world.  A hypothesis of
the laws of `+soft-done` since the round of 2026-12-20 (debt (WALK-LAW)): it speaks of the calls whose fall
walks a noun of the cuts along the callee's need, and of no other. -/
def WalkLaw (w : World σ) (s : GenSf TM) (rq : List Req) : Prop :=
  ∀ sR rq1 store1, softRecord (rq ++ w.frames) s w.store [] = some (sR, rq1, store1) →
    WalkOK w.O (A 0) rq1 ⟨sR.g, sR.soft, HoonMap.empty⟩ (TreapMap.tap sR.soft)

/-- **(SOFT-EMIT), open => closed**: where `+soft-done` closes the state under the requests, a result of the
open code with the soft steps (`RunS`) is a result of the closed code (`Run`), up to the content of mean frames,
for a blind oracle.  Under `RecordLaw` (phase I), `DoneOK` (`CallOK` at every hybrid state: debt D25) and
`WalkLaw` (the walks of the round of 2026-12-20: debt (WALK-LAW)). -/
theorem soft_done {need : Bell → Option NeedOrd} (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req)
    (hR : RecordLaw w s t rq) (hH : DoneOK need w s t rq) (hWk : WalkLaw w s rq) (hCl : Closes w s rq = true)
    (hB : OracleBlind w.O need) :
    ∀ r, RunS w s t rq = some r → ∃ r', Run w s t rq = some r' ∧ blur (some r) = blur (some r') := by
  intro r hr
  unfold Closes at hCl
  cases hrec : softRecord (rq ++ w.frames) s w.store [] with
  | none => rw [hrec] at hCl; cases hCl
  | some x =>
    obtain ⟨sR, rq1, store1⟩ := x
    rw [hrec] at hCl
    cases hd : softDone softEmit TreapMap.tap sR with
    | none => simp [hd] at hCl
    | some g1 =>
      obtain ⟨hnl, hrun⟩ := hR sR rq1 store1 hrec
      have hH' := hH sR rq1 store1 hrec
      unfold RunS at hr
      cases h0 : runSoft w.O (unpM s.g) (softX w.O (A 0) s (rq ++ w.frames)) (rq ++ w.frames) (A 0) w.st w.store
          w.trace t with
      | none => rw [h0] at hr; cases hr
      | some r0 =>
        rw [h0] at hr
        have hr0 : r0.1 = r := Option.some.inj hr
        have h1 := hrun r0 h0
        rw [softX_strip w.O (A 0) sR hnl] at h1
        -- the fold
        have hD : softDoneL softEmit (TreapMap.tap sR.soft) sR.g = some ((), g1) := by
          unfold softDone at hd
          by_cases hdr : sR.g.drop = true
          · cases ht : TreapMap.tap sR.soft with
            | nil =>
              rw [if_pos hdr] at hd; cases hd; rfl
            | cons a l =>
              obtain ⟨o, e⟩ := a
              rw [ht] at hH'
              exact absurd hH'.1.nodrop (by
                show ¬ sR.g.drop = false
                rw [hdr]; simp)
          · rw [if_neg hdr] at hd
            cases hl : softDoneL softEmit (TreapMap.tap sR.soft) sR.g with
            | none => rw [hl] at hd; cases hd
            | some p =>
              rw [hl] at hd
              obtain ⟨u, g⟩ := p
              cases hd; rfl
        obtain ⟨r', hr', hb, _⟩ := softDoneL_run w.O (A 0) hB rq1 t (TreapMap.tap sR.soft)
          ⟨sR.g, sR.soft, HoonMap.empty⟩ g1 (fun x => HoonMap.get_empty x)
          (by
            rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
            exact (TreapMap.tap_pairwise sR.soft).imp fun h => h.1)
          (fun x e => (TreapMap.mem_tap sR.soft x e).symm) hH' (hWk sR rq1 store1 hrec) hD w.st store1 w.trace r0 h1
        refine ⟨r'.1, ?_, by rw [← hr0]; exact hb⟩
        unfold Run
        rw [hrec]
        simp only [Option.bind_some, hd, hr', Option.map_some]

/-- **The body of a function at `mono` `|`, CLOSED, without `SoftEmit`** (`cls_lawRUNP_closed_done` with law 5.7
replaced by its two parts in the direction open => closed): the code that `+soft-done` makes of the state after
`+run` gives what the plain interpreter gives, up to the content of mean frames.  Beyond the premises of
`cls_lawRUNSP_done`: `+soft-done` closes `s1` under the requests of the need handed back (`hC1`), `RecordLaw`
there (phase I, NOT proved), `DoneOK` there (debt D25, the tower pass) and `WalkLaw` there (the walks of the round
of 2026-12-20, debt (WALK-LAW)). -/
theorem cls_lawRUNP_done_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm)
    (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
    (hw : w.okS s0 [] = true)
    (hO : OracleAt w.O code env.need fuel 0) (hSame : OracleSame w.O env.need)
    (hF : Fits code nm subj)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true)
    (hC1 : Closes w s1 (about subj nex.th.there nex.laz f) = true)
    (hR1 : RecordLaw w s1 nex.th (about subj nex.th.there nex.laz f))
    (hH1 : DoneOK env.need w s1 nex.th (about subj nex.th.there nex.laz f))
    (hW1 : WalkLaw w s1 (about subj nex.th.there nex.laz f)) :
    blur (Run w s1 nex.th (about subj nex.th.there nex.laz f)) =
      blur (nommF libT (A 0) code fuel w.trace subj nm) := by
  obtain ⟨f', he⟩ := cls_lawRUNSP_done env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre w subj fuel f hw
    hO hF hs
  have he' : blur (RunS w s1 nex.th (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      blur (match nommF libT (A 0) code fuel w.trace subj nm with
        | some (Tone.zero v) => KS w s0 CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  have e2 : blur (match nommF libT (A 0) code fuel w.trace subj nm with
        | some (Tone.zero v) => KS w s0 CGoalL.done v f' []
        | r => r) = blur (nommF libT (A 0) code fuel w.trace subj nm) := by
    cases hn : nommF libT (A 0) code fuel w.trace subj nm with
    | none => rfl
    | some r => cases r <;> rfl
  rw [e2] at he'
  cases hrs : RunS w s1 nex.th (about subj nex.th.there nex.laz f) with
  | none =>
    rw [hrs] at he'
    cases hn : nommF libT (A 0) code fuel w.trace subj nm with
    | none => rw [hn] at hs; cases hs
    | some r => rw [hn] at he'; cases r <;> cases he'
  | some r =>
    obtain ⟨r', hr', hb⟩ := soft_done w s1 nex.th _ hR1 hH1 hW1 hC1 ⟨hSame, hO.trace⟩ r hrs
    rw [hr', ← hb, ← hrs]; exact he'

end Formalization.SkaModel.RunSpec
