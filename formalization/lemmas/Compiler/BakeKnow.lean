import lemmas.Compiler.BakeTouch
import lemmas.Compiler.RegisterFastCut
import lemmas.Hoon.SoftTank

/-!
# `+know`, case by case (track P)

The trap of the pill's `+know` (`kwTrap`, cut into its cases by
`tools/gen/bakecut.py`) against the model `Bake.knowGo` (`Ska/Know.lean`).

The gates `dat` and `res` are passed in the sample and slammed, so every
lemma takes "this gate noun computes this function" as two hypotheses:

* `hdat : ∀ b, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b))`
  (the shape of `DatLinkAt`), the model's `dat` being `fun b => (datF b).map (·.core)`;
* `hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB = (res b k).map Bell.toNoun`.

`KwAt n`: the trap on the nomm `n`, any subject sock-anno and any sites so
far, is `knowGo` on `n`.  One lemma per case of the `?-`, each from `KwAt` of
the sub-nomms; `kw_trap` is the induction, on the nomms with no `%10` at axis
`0` (`NoAx0`: every nomm of the analysis).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-- The subject of the trap of `+know`: `[trap fold sub gen gate]`, the gate
`[kwBat [nomm sub dat res] ana]`. -/
def kwT (fold : Bool) (s : Sock) (src : Noun) (st : List Site) (nN subN datG resG : Noun) : Noun :=
  C kwTrap (C (loob fold) (C (C s.toNoun src) (C (listN (st.map siteN))
    (C kwBat (C (C nN (C subN (C datG resG))) ana)))))

/-- The noun of a product of the trap, `[[nomm prod] gen]`. -/
def kwOut (r : (Nomm × Anno) × List Site) : Noun :=
  C (C r.1.1.toNoun (C r.1.2.sock.toNoun r.1.2.src)) (listN (r.2.map siteN))

/-- The trap of `+know` on the nomm `n` is `knowGo` on `n`, from any subject
sock-anno and any sites. -/
def KwAt (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell)
    (subN datG resG : Noun) (n : Nomm) : Prop :=
  ∀ (s : Sock) (src : Noun) (st : List Site),
    nock (kwT fold s src st n.toNoun subN datG resG) kwTrap = (knowGo fold dat res n ⟨s, src⟩ st).map kwOut

/-- The part of the trap that a nomm is sent to. -/
def kwPart : Nomm → Noun
  | Nomm.cons _ _ => kwCons
  | Nomm.n0 _ => kwN0
  | Nomm.n1 _ => kwN1
  | Nomm.n2 _ _ _ => kwN2
  | Nomm.n3 _ => kwN3
  | Nomm.n4 _ => kwN4
  | Nomm.n5 _ _ => kwN5
  | Nomm.n6 _ _ _ => kwN6
  | Nomm.n7 _ _ => kwN7
  | Nomm.n10 _ _ _ => kwN10
  | Nomm.n11s _ _ _ => kwN11s
  | Nomm.n11d _ _ _ _ => kwN11d
  | Nomm.n12 _ _ => kwN12
  | Nomm.mean _ _ _ _ _ => kwMean

set_option maxHeartbeats 2000000 in
/-- **The dispatch of the trap** on the nomm: the `?-` sends each case to its part. -/
theorem kw_dispatch (fold : Bool) (s : Sock) (src : Noun) (st : List Site) (subN datG resG : Noun) (n : Nomm) :
    nock (kwT fold s src st n.toNoun subN datG resG) kwTrap
      = nock (kwT fold s src st n.toNoun subN datG resG) (kwPart n) := by
  rw [congrArg (nock (kwT fold s src st n.toNoun subN datG resG)) kwTrap_eq]
  cases n <;>
    simp [nock_exec, kwT, Nomm.toNoun, kwPart, wut_nomm_toNoun, kwN11_eq, Tag.mean]

theorem lit_n1 (x : Noun) : lit (Nomm.n1 x) = some x := rfl

/-- A nomm is a literal, or its noun is a cell whose head is not `1`. -/
theorem lit_cases (n : Nomm) :
    (∃ x, n = Nomm.n1 x) ∨ (lit n = none ∧ ∃ a b, n.toNoun = C a b ∧ eqCode (A 1) a = A 1) := by
  cases n with
  | n1 x => exact Or.inl ⟨x, rfl⟩
  | cons p q =>
    refine Or.inr ⟨rfl, _, _, rfl, ?_⟩
    unfold eqCode
    exact if_neg fun h => nomm_toNoun_ne_atom p 1 h.symm
  | _ => exact Or.inr ⟨rfl, _, _, rfl, by simp [eqCode, Tag.mean]⟩

/-- **The test `?=(hint-free tag)`** on any subject that holds the tag at `ax`. -/
theorem hf_run (S : Noun) (ax tag : Nat) (h : slot? ax S = some (A tag)) :
    nock S (hfF ax) = some (loob (hintFree tag)) := by
  unfold hfF hfT
  simp only [hintFree, hintSafe, stopTag, Tag.hunk, Tag.hand, Tag.mean, Tag.lose, Tag.spot, Tag.fast, Tag.memo]
  by_cases h1 : tag = 0x6b6e7568
  · subst h1; simp [nock_exec, h, eqCode_atom]
  by_cases h2 : tag = 0x646e6168
  · subst h2; simp [nock_exec, h, eqCode_atom]
  by_cases h3 : tag = 0x6e61656d
  · subst h3; simp [nock_exec, h, eqCode_atom]
  by_cases h4 : tag = 0x65736f6c
  · subst h4; simp [nock_exec, h, eqCode_atom]
  by_cases h5 : tag = 0x746f7073
  · subst h5; simp [nock_exec, h, eqCode_atom]
  by_cases h6 : tag = 0x74736166
  · subst h6; simp [nock_exec, h, eqCode_atom]
  by_cases h7 : tag = 0x6f6d656d
  · subst h7; simp [nock_exec, h, eqCode_atom]
  · have e1 : ¬ (0x6b6e7568 = tag) := fun e => h1 e.symm
    have e2 : ¬ (0x646e6168 = tag) := fun e => h2 e.symm
    have e3 : ¬ (0x6e61656d = tag) := fun e => h3 e.symm
    have e4 : ¬ (0x65736f6c = tag) := fun e => h4 e.symm
    have e5 : ¬ (0x746f7073 = tag) := fun e => h5 e.symm
    have e6 : ¬ (0x74736166 = tag) := fun e => h6 e.symm
    have e7 : ¬ (0x6f6d656d = tag) := fun e => h7 e.symm
    simp [nock_exec, h, eqCode_atom, h1, h2, h3, h4, h5, h6, h7, e1, e2, e3, e4, e5, e6, e7, loob]

/-- The two branches of `?:(=(new nomm) nomm new)` are the same noun. -/
theorem ite_same_some (a b : Noun) : (if a = b then some b else some a) = some a := by
  split
  · rename_i h; rw [h]
  · rfl

section Cases

variable (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) (subN datG resG : Noun)

/-- The rules of every case: the subject and the product unfolded, the
model's helpers, the arms of the library. -/
local macro "kw_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [nock_exec, kwT, kwOut, Nomm.toNoun, known, litAnno, sock_toNoun_mk, sock_void_toNoun, Cape.toNoun,
      Tag.void, Anno.dunno, Sock.dunno, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, safe_nomm.arm_at,
      safe_nomm_arm, $ts,*])

/-- **`[%1 *]`**: a literal. -/
theorem kw_n1 (p : Noun) : KwAt fold dat res subN datG resG (Nomm.n1 p) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN1 = _
  rw [kwN1_eq]
  kw_simp [knowGo]

set_option maxHeartbeats 2000000 in
/-- **`[%12 *]`**: both operands, no fold. -/
theorem kw_n12 (p q : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.n12 p q) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN12 = _
  rw [kwN12_eq]
  simp only [KwAt, kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hp, hq, hr, hr2]
  · kw_simp [hp, hq, hr, hr2]

set_option maxHeartbeats 4000000 in
/-- **`[%3 *]`**: the cell test of a fully known, safely computed operand is a literal. -/
theorem kw_n3 (p : Nomm) (hp : KwAt fold dat res subN datG resG p) :
    KwAt fold dat res subN datG resG (Nomm.n3 p) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN3 = _
  rw [kwN3_eq]
  simp only [KwAt, kwT] at hp
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  have hs := safe_nomm_gate ana np
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hp ⊢
  · kw_simp [hp, hr]
  · rcases sp with _ | ⟨c, d⟩
    · kw_simp [hp, hr]
    have ha := ca_all_gate (C ca.battery lib) c
    cases hall : Ca.all c <;> rw [hall] at ha
    · kw_simp [hp, hr, ha, hall]
    cases hsf : safeNomm np <;> rw [hsf] at hs
    · kw_simp [hp, hr, ha, hall, hs, hsf]
    rcases d with a | ⟨x, y⟩ <;> kw_simp [hp, hr, ha, hall, hs, hsf, isCellN]

set_option maxHeartbeats 4000000 in
/-- **`[%4 *]`**: the increment of a fully known, safely computed atom is a literal. -/
theorem kw_n4 (p : Nomm) (hp : KwAt fold dat res subN datG resG p) :
    KwAt fold dat res subN datG resG (Nomm.n4 p) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN4 = _
  rw [kwN4_eq]
  simp only [KwAt, kwT] at hp
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  have hs := safe_nomm_gate ana np
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hp ⊢
  · kw_simp [hp, hr]
  · rcases sp with _ | ⟨c, d⟩
    · kw_simp [hp, hr]
    have ha := ca_all_gate (C ca.battery lib) c
    cases hall : Ca.all c <;> rw [hall] at ha
    · kw_simp [hp, hr, ha, hall]
    rcases d with a | ⟨x, y⟩
    · cases hsf : safeNomm np <;> rw [hsf] at hs <;> kw_simp [hp, hr, ha, hall, hs, hsf]
    · kw_simp [hp, hr, ha, hall]

set_option maxHeartbeats 4000000 in
/-- **`[%7 *]`**: the second operand under the product of the first; a literal after a safe computation drops it. -/
theorem kw_n7 (p q : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.n7 p q) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN7 = _
  rw [kwN7_eq]
  simp only [KwAt, kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨sp, srcp⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hp, hq, hr, hr2]
  have hs := safe_nomm_gate ana np
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hp hq ⊢
  · kw_simp [hp, hq, hr, hr2]
  · rcases lit_cases nq with ⟨x, rfl⟩ | ⟨hl, a, b, e, h1⟩
    · cases hsf : safeNomm np <;> rw [hsf] at hs <;> kw_simp [hp, hq, hr, hr2, hs, hsf, lit_n1]
    · kw_simp [hp, hq, hr, hr2, hl, e, h1]

set_option maxHeartbeats 4000000 in
/-- **`[%11 @ *]`**: a static hint; a literal under a hint that it can drop is the literal. -/
theorem kw_n11s (tag : Nat) (q : Nomm) (body : Noun) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.n11s tag q body) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN11s = _
  rw [kwN11s_eq, kwHfS_ax]
  simp only [KwAt, kwT] at hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res q ⟨s, src⟩ st with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hq, hr]
  have hh := fun S => hf_run S 2034 tag
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hq ⊢
  · kw_simp [hq, hr]
  · cases hf : hintFree tag <;> rw [hf] at hh
    · kw_simp [hq, hr, hh]
    rcases lit_cases nq with ⟨x, rfl⟩ | ⟨hl, a, b, e, h1⟩
    · kw_simp [hq, hr, hh, lit_n1]
    · kw_simp [hq, hr, hh, hl, e, h1]

set_option maxHeartbeats 4000000 in
/-- **`[%11 ^ *]`**: a dynamic hint; a literal under a hint that it can drop,
after a safe hint formula, is the literal. -/
theorem kw_n11d (tag : Nat) (h q : Nomm) (body : Noun) (hh' : KwAt fold dat res subN datG resG h)
    (hq : KwAt fold dat res subN datG resG q) : KwAt fold dat res subN datG resG (Nomm.n11d tag h q body) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN11d = _
  rw [kwN11d_eq, kwHfD_ax]
  simp only [KwAt, kwT] at hh' hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res h ⟨s, src⟩ st with _ | ⟨⟨nh, ⟨sh, srch⟩⟩, sth⟩
  · kw_simp [hh', hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ sth with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hh', hq, hr, hr2]
  have hh := fun S => hf_run S 8164 tag
  have hs := safe_nomm_gate ana nh
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hh' hq ⊢
  · kw_simp [hh', hq, hr, hr2]
  · cases hf : hintFree tag <;> rw [hf] at hh
    · kw_simp [hh', hq, hr, hr2, hh]
    cases hsf : safeNomm nh <;> rw [hsf] at hs
    · kw_simp [hh', hq, hr, hr2, hh, hs, hsf]
    rcases lit_cases nq with ⟨x, rfl⟩ | ⟨hl, a, b, e, h1⟩
    · kw_simp [hh', hq, hr, hr2, hh, hs, hsf, lit_n1]
    · kw_simp [hh', hq, hr, hr2, hh, hs, hsf, hl, e, h1]

set_option maxHeartbeats 4000000 in
/-- **`[^ *]`**: a cons of two literals is a literal. -/
theorem kw_cons (p q : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.cons p q) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwCons = _
  rw [kwCons_eq]
  simp only [KwAt, kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hp, hq, hr, hr2]
  have hk := so_knit_pill sp sq
  have hc := pi_cons_gate (C pi.battery lib) srcp srcq
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hp hq ⊢
  · kw_simp [hp, hq, hr, hr2, so.lib.arm_at, so_lib_arm, so.knit.arm_at, so_knit_arm, hk, pi.lib.arm_at, pi_lib_arm,
      pi.cons.arm_at, pi_cons_arm, hc, nock_ite, ite_same_some]
  · rcases lit_cases np with ⟨x, rfl⟩ | ⟨hl, a, b, e, h1⟩
    · rcases lit_cases nq with ⟨y, rfl⟩ | ⟨hl2, a2, b2, e2, h2⟩
      · kw_simp [hp, hq, hr, hr2, lit_n1]
      · kw_simp [hp, hq, hr, hr2, so.lib.arm_at, so_lib_arm, so.knit.arm_at, so_knit_arm, hk, pi.lib.arm_at,
          pi_lib_arm, pi.cons.arm_at, pi_cons_arm, hc, nock_ite, ite_same_some, lit_n1, hl2, e2, h2]
    · kw_simp [hp, hq, hr, hr2, so.lib.arm_at, so_lib_arm, so.knit.arm_at, so_knit_arm, hk, pi.lib.arm_at,
        pi_lib_arm, pi.cons.arm_at, pi_cons_arm, hc, nock_ite, ite_same_some, hl, e, h1]

set_option maxHeartbeats 8000000 in
/-- **`[%5 *]`**: the equality of two fully known, safely computed operands is a literal. -/
theorem kw_n5 (p q : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.n5 p q) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN5 = _
  rw [kwN5_eq]
  simp only [KwAt, kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hp, hq, hr, hr2]
  have hsp := safe_nomm_gate ana np
  have hsq := safe_nomm_gate ana nq
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hp hq ⊢
  · kw_simp [hp, hq, hr, hr2]
  rcases sp with _ | ⟨cp, dp⟩
  · kw_simp [hp, hq, hr, hr2]
  have hap := ca_all_gate (C ca.battery lib) cp
  cases hallp : Ca.all cp <;> rw [hallp] at hap
  · kw_simp [hp, hq, hr, hr2, hap, hallp]
  cases hsfp : safeNomm np <;> rw [hsfp] at hsp
  · kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp]
  rcases sq with _ | ⟨cq, dq⟩
  · kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp]
  have haq := ca_all_gate (C ca.battery lib) cq
  cases hallq : Ca.all cq <;> rw [hallq] at haq
  · kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp, haq, hallq]
  cases hsfq : safeNomm nq <;> rw [hsfq] at hsq
  · kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp, haq, hallq, hsq, hsfq]
  by_cases hd : dp = dq
  · subst hd
    kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp, haq, hallq, hsq, hsfq, eqCode_self]
  · have h5 : eqCode dp dq = A 1 := by unfold eqCode; exact if_neg hd
    kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp, haq, hallq, hsq, hsfq, h5, hd]

set_option maxHeartbeats 4000000 in
/-- The end of the case `[%0 *]`, with the product `prod` of the read
pushed: the read of a fully known part is a literal. -/
theorem kw_n0fold (p : Nat) (s2 : Sock) (src2 : Noun) (s : Sock) (src : Noun) (st : List Site) :
    nock (C (C s2.toNoun src2) (kwT fold s src st (C (A 0) (A p)) subN datG resG)) kwN0Fold
      = some (kwOut (match fold, known s2 with
          | true, some d => ((Nomm.n1 d, ⟨s2, A 0⟩), st)
          | _, _ => ((Nomm.n0 p, ⟨s2, src2⟩), st))) := by
  rw [kwN0Fold_eq]
  cases fold <;> simp only [kwT, loob, if_true, Bool.false_eq_true, if_false]
  · kw_simp []
  · rcases s2 with _ | ⟨c, d⟩
    · kw_simp []
    have ha := ca_all_gate (C ca.battery lib) c
    cases hall : Ca.all c <;> rw [hall] at ha <;> kw_simp [ha, hall]

set_option maxHeartbeats 4000000 in
/-- **`[%0 *]`**: a read; of a fully known part, a literal. -/
theorem kw_n0 (p : Nat) : KwAt fold dat res subN datG resG (Nomm.n0 p) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN0 = _
  rw [kwN0_eq]
  have hf := fun s2 src2 => kw_n0fold fold subN datG resG p s2 src2 s src st
  simp only [knowGo]
  by_cases h0 : p = 0
  · subst h0
    kw_simp [eqCode_atom]
  have h0' : ¬ (0 = p) := fun e => h0 e.symm
  rw [if_neg h0]
  by_cases h1 : p = 1
  · subst h1
    have hf1 := hf s src
    simp only [kwT] at hf1
    cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hf1
    · kw_simp [eqCode_atom, hf1]
    · rcases s with _ | ⟨c, d⟩ <;> simp only [sock_void_toNoun, sock_toNoun_mk, Tag.void] at hf1
      · kw_simp [eqCode_atom, hf1]
      · cases hall : Ca.all c <;> kw_simp [eqCode_atom, hf1, hall]
  · have h1' : ¬ (1 = p) := fun e => h1 e.symm
    rw [if_neg h1]
    have hpull := so_pull_pill s p
    have hslot := pi_slot_pill src p (by omega)
    rcases hpl : So.pull s p with _ | s2 <;> rw [hpl] at hpull
    · kw_simp [eqCode_atom, h0', h1', so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, hpull, hpl, pi.lib.arm_at,
        pi_lib_arm, pi.slot.arm_at, pi_slot_arm, hslot]
    have hf2 := hf s2 (Pi.slot src p)
    simp only [kwT] at hf2
    cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hf2
    · kw_simp [eqCode_atom, h0', h1', so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, hpull, hpl, pi.lib.arm_at,
        pi_lib_arm, pi.slot.arm_at, pi_slot_arm, hslot, hf2]
    · rcases s2 with _ | ⟨c, d⟩ <;> simp only [sock_void_toNoun, sock_toNoun_mk, Tag.void, Option.map_some] at hf2 hpull
      · kw_simp [eqCode_atom, h0', h1', so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, hpull, hpl,
          pi.lib.arm_at, pi_lib_arm, pi.slot.arm_at, pi_slot_arm, hslot, hf2]
      · cases hall : Ca.all c <;>
          kw_simp [eqCode_atom, h0', h1', so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, hpull, hpl,
            pi.lib.arm_at, pi_lib_arm, pi.slot.arm_at, pi_slot_arm, hslot, hf2, hall]

set_option maxHeartbeats 4000000 in
/-- The case `[%6 *]` when the condition is not known, with the product of
the condition pushed: both branches, and `+double-int` of their products. -/
theorem kw_n6gen (p q r : Nomm) (hq : KwAt fold dat res subN datG resG q) (hr' : KwAt fold dat res subN datG resG r)
    (np : Nomm) (sp : Sock) (srcp : Noun) (s : Sock) (src : Noun) (stp : List Site) :
    nock (C (C np.toNoun (C sp.toNoun srcp)) (kwT fold s src stp (Nomm.n6 p q r).toNoun subN datG resG)) kwN6Gen
      = ((knowGo fold dat res q ⟨s, src⟩ stp).bind fun qq =>
          (knowGo fold dat res r ⟨s, src⟩ qq.2).map fun rr =>
            ((Nomm.n6 np qq.1.1 rr.1.1, doubleInt qq.1.2 rr.1.2), rr.2)).map kwOut := by
  rw [kwN6Gen_eq]
  simp only [KwAt, kwT] at hq hr'
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hq, hr2]
  rcases hr3 : knowGo fold dat res r ⟨s, src⟩ stq with _ | ⟨⟨nr, ⟨sr, srcr⟩⟩, str⟩
  · kw_simp [hq, hr', hr2, hr3]
  have hd := double_int_pill ⟨sq, srcq⟩ ⟨sr, srcr⟩
  simp only [Anno.toNoun] at hd
  kw_simp [hq, hr', hr2, hr3, double_int.arm_at, double_int_arm, hd]

set_option maxHeartbeats 8000000 in
/-- **`[%6 *]`**: under a fully known, safely computed condition `0` or `1`,
the branch taken; otherwise both. -/
theorem kw_n6 (p q r : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q)
    (hr' : KwAt fold dat res subN datG resG r) : KwAt fold dat res subN datG resG (Nomm.n6 p q r) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN6 = _
  rw [kwN6_eq]
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · simp only [KwAt, kwT] at hp
    kw_simp [hp, hr]
  have hg := kw_n6gen fold dat res subN datG resG p q r hq hr' np sp srcp s src stp
  have hs := safe_nomm_gate ana np
  simp only [KwAt, kwT, Nomm.toNoun] at hp hq hr' hg
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hp hq hr' hg ⊢
  · kw_simp [hp, hr, hg]
  rcases sp with _ | ⟨c, d⟩ <;> simp only [sock_void_toNoun, sock_toNoun_mk, Tag.void] at hg
  · kw_simp [hp, hr, hg]
  have ha := ca_all_gate (C ca.battery lib) c
  cases hall : Ca.all c <;> rw [hall] at ha
  · kw_simp [hp, hr, hg, ha, hall]
  cases hsf : safeNomm np <;> rw [hsf] at hs
  · kw_simp [hp, hr, hg, ha, hall, hs, hsf]
  rcases d with a | ⟨x, y⟩
  · rcases a with _ | _ | a
    · kw_simp [hp, hq, hr, hg, ha, hall, hs, hsf, eqCode_atom]
    · kw_simp [hp, hr', hr, hg, ha, hall, hs, hsf, eqCode_atom]
    · kw_simp [hp, hr, hg, ha, hall, hs, hsf, eqCode_atom]
  · kw_simp [hp, hr, hg, ha, hall, hs, hsf, eqCode]

set_option maxHeartbeats 4000000 in
/-- **`[%mean *]`**: the call of the hint is a site; `res` names its variant. -/
theorem kw_mean (resB resS resC : Noun) (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB
      = (res b k).map Bell.toNoun) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun)
    (hp : KwAt fold dat res subN datG (C resB (C resS resC)) p)
    (hq : KwAt fold dat res subN datG (C resB (C resS resC)) q) :
    KwAt fold dat res subN datG (C resB (C resS resC)) (Nomm.mean p b q body k) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwMean = _
  rw [kwMean_eq]
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · simp only [KwAt, kwT] at hp
    kw_simp [hp, hr]
  have hv := hres b sp
  have hq2 : nock (C kwTrap (C (loob fold) (C (C s.toNoun src) (C (C (C b.toNoun sp.toNoun) (listN (stp.map siteN)))
      (C kwBat (C (C q.toNoun (C subN (C datG (C resB (C resS resC))))) ana)))))) kwTrap
      = (knowGo fold dat res q ⟨s, src⟩ ((b, sp) :: stp)).map kwOut := hq s src ((b, sp) :: stp)
  simp only [KwAt, kwT] at hp
  rcases hrs : res b sp with _ | v <;> rw [hrs] at hv
  · kw_simp [hp, hr, hv, hrs]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ ((b, sp) :: stp) with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩ <;> rw [hr2] at hq2
  · kw_simp [hp, hr, hv, hrs, hq2, hr2]
  · kw_simp [hp, hr, hv, hrs, hq2, hr2, Tag.mean]

set_option maxHeartbeats 8000000 in
/-- **`[%2 *]`**: a direct call is a site; `res` names its variant, and its
product is the callee's, patched for what the site knows (`dat`). -/
theorem kw_n2 (datF : Bell → Option (FDatum FinMap)) (datB datS datC resB resS resC : Noun)
    (hdat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b)))
    (hd : ∀ b, dat b = (datF b).map fun d => d.core)
    (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB = (res b k).map Bell.toNoun)
    (p q : Nomm) (info : Option (Bell × Option Noun))
    (hp : KwAt fold dat res subN (C datB (C datS datC)) (C resB (C resS resC)) p)
    (hq : KwAt fold dat res subN (C datB (C datS datC)) (C resB (C resS resC)) q) :
    KwAt fold dat res subN (C datB (C datS datC)) (C resB (C resS resC)) (Nomm.n2 p q info) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN2 = _
  rw [kwN2_eq]
  simp only [KwAt, kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · kw_simp [hp, hq, hr, hr2]
  rcases info with _ | ⟨b, mk⟩
  · kw_simp [hp, hq, hr, hr2, unitNoun]
  have hv := hres b sp
  have hdb := hdat b
  rcases hrs : res b sp with _ | v <;> rw [hrs] at hv
  · kw_simp [hp, hq, hr, hr2, unitNoun, hv, hrs]
  rcases hdf : datF b with _ | d <;> rw [hdf] at hdb
  · kw_simp [hp, hq, hr, hr2, unitNoun, hv, hrs, hdb, hd, hdf, siteN]
  · have hpp := patch_prod_pill d.prod d.map sp
    have hcm := pi_compose_pill (patchProd d.prod d.map sp).src srcp
    simp only [Anno.toNoun] at hpp
    kw_simp [hp, hq, hr, hr2, unitNoun, hv, hrs, hdb, hd, hdf, FDatum.toNoun, FDatum.core, patch_prod.arm_at,
      patch_prod_arm, hpp, pi.lib.arm_at, pi_lib_arm, pi.compose.arm_at, pi_compose_arm, hcm, siteN]

/-! ### `[%10 *]` -/

/-- **The trap of the `+mole` of `[%10 *]`**, `|.(.*([x y] [%10 [a %0 2] %0 3]))`,
run by `+mink` in the subject of the case with `rec` and `don` pushed: the
edit of `y` at `a` by `x`, or a crash. -/
theorem kw_moleTrap (lib : Lib) (gul : Noun) (t : Trace) (a : Nat) (ha : 1 ≤ a)
    (x y pd pr X1 X2 X3 X4 X5 X6 vN qN : Noun) :
    minkR lib gul t (C kwMoleTrap (C (C (C (A 1) y) pr) (C (C (C (A 1) x) pd) (C X1 (C X2 (C X3 (C X4 (C X5
        (C (C (C (A 10) (C (C (A a) vN) qN)) X6) ana)))))))))
        (C (A 9) (C (A 2) (C (A 0) (A 1))))
      = some (match edit? a x y with
          | some u => Tone.zero u
          | none => Tone.two t) := by
  have h0 : ¬ (a = 0) := by omega
  simp only [mink_exec, kwMoleTrap_eq, nock_exec, h0, if_false]
  cases edit? a x y <;> rfl

/-- **The slam of `+mole`** on the trap, on any subject that holds layer 4
where the formula reads it: `[~ v]` where `+mink` runs the trap to `v`, `~`
where it crashes. -/
theorem kw_mole {l4 vb : Noun} (hS : SoftIn l4 vb) (S : Noun) (hl : slot? 0x7ffff S = some l4) (v : Noun) (b : Bool)
    (htap : ∀ (lib : Lib) gul t, minkR lib gul t (C kwMoleTrap S) (C (A 9) (C (A 2) (C (A 0) (A 1))))
      = some (if b then Tone.zero v else Tone.two t)) :
    nock S kwN10Mole = some (unitN (if b then some v else none)) := by
  obtain ⟨B, hB⟩ := mole_arm hS
  have hg := mole_gate hS ⟨slamGate nock, fun _ => none, fun _ _ => none, fun _ => A 0⟩ (fun _ _ => rfl)
    (C kwMoleTrap S) v b htap
  rw [kwN10Mole_eq]
  simp only [nock_exec, hl, hS.mole, hB, hg, Option.bind_some]

set_option maxHeartbeats 4000000 in
/-- **The `lit=(unit)` of `[%10 *]`**, with `rec` and `don` pushed: the edit
of two literals where it exists. -/
theorem kw_n10lit (a : Nat) (ha : 1 ≤ a) (v q nd nr : Nomm) (pd pr : Noun) (s : Sock) (src : Noun) (st : List Site) :
    nock (C (C nr.toNoun pr) (C (C nd.toNoun pd) (kwT fold s src st (Nomm.n10 a v q).toNoun subN datG resG))) kwN10Lit
      = some (unitN (match fold, lit nd, lit nr with
          | true, some x, some y => edit? a x y
          | _, _, _ => none)) := by
  rw [kwN10Lit_eq]
  cases fold <;> simp only [kwT, loob, if_true, Bool.false_eq_true, if_false]
  · kw_simp [unitN]
  · rcases lit_cases nd with ⟨x, rfl⟩ | ⟨hl, a1, b1, e, h1⟩
    · rcases lit_cases nr with ⟨y, rfl⟩ | ⟨hl2, a2, b2, e2, h2⟩
      · have ht := fun (lib : Lib) gul t => kw_moleTrap lib gul t a ha x y pd pr kwTrap (A 0) (C s.toNoun src)
          (listN (st.map siteN)) kwBat (C subN (C datG resG)) v.toNoun q.toNoun
        have hl4 : slot? 0x7ffff (C (C (C (A 1) y) pr) (C (C (C (A 1) x) pd) (C kwTrap (C (A 0) (C (C s.toNoun src)
            (C (listN (st.map siteN)) (C kwBat (C (C (C (A 10) (C (C (A a) v.toNoun) q.toNoun))
              (C subN (C datG resG))) ana)))))))) = some layer4 := by
          simp only [nock_exec]
        rcases he : edit? a x y with _ | u <;> rw [he] at ht
        · have hm := kw_mole softIn_layer4 _ hl4 (A 0) false ht
          kw_simp [lit_n1, hm, he, unitN]
        · have hm := kw_mole softIn_layer4 _ hl4 u true ht
          kw_simp [lit_n1, hm, he, unitN]
      · kw_simp [lit_n1, hl2, e2, h2, unitN]
    · kw_simp [hl, e, h1, unitN]

set_option maxHeartbeats 4000000 in
/-- **The end of `[%10 *]`**, with `lit`, `rec` and `don` pushed: the literal,
or the edit with `+darn:so` of the socks and `+edit:pi` of the provenances. -/
theorem kw_n10rest (a : Nat) (ha : 1 ≤ a) (v q nd nr : Nomm) (sd sr : Sock) (srcd srcr : Noun) (l : Option Noun)
    (s : Sock) (src : Noun) (st : List Site) :
    nock (C (unitN l) (C (C nr.toNoun (C sr.toNoun srcr)) (C (C nd.toNoun (C sd.toNoun srcd))
        (kwT fold s src st (Nomm.n10 a v q).toNoun subN datG resG)))) kwN10Rest
      = (match l with
          | some u => some ((Nomm.n1 u, litAnno u), st)
          | none => (So.darn sr a sd).map fun s' =>
              ((Nomm.n10 a nd nr, (⟨s', Pi.edit srcr a srcd⟩ : Anno)), st)).map kwOut := by
  rw [kwN10Rest_eq]
  cases l with
  | some u => kw_simp [unitN]
  | none =>
    have hd := so_darn_pill sr a sd
    have he := pi_edit_pill srcr a ha srcd
    rcases hdn : So.darn sr a sd with _ | s' <;> rw [hdn] at hd <;>
      kw_simp [unitN, so.lib.arm_at, so_lib_arm, so.darn.arm_at, so_darn_arm, hd, pi.lib.arm_at, pi_lib_arm,
        pi.edit.arm_at, pi_edit_arm, he, hdn]

set_option maxHeartbeats 8000000 in
/-- **`[%10 *]`** at an axis of at least `1`: the edit of two literals is a
literal (by `+mole`); otherwise `+darn:so` and `+edit:pi`. -/
theorem kw_n10 (a : Nat) (ha : 1 ≤ a) (v q : Nomm) (hv : KwAt fold dat res subN datG resG v)
    (hq : KwAt fold dat res subN datG resG q) : KwAt fold dat res subN datG resG (Nomm.n10 a v q) := by
  intro s src st
  rw [kw_dispatch]
  show nock _ kwN10 = _
  rw [kwN10_eq]
  simp only [knowGo]
  rcases hr : knowGo fold dat res v ⟨s, src⟩ st with _ | ⟨⟨nd, ⟨sd, srcd⟩⟩, std⟩
  · simp only [KwAt, kwT] at hv
    kw_simp [hv, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ std with _ | ⟨⟨nr, ⟨sr, srcr⟩⟩, str⟩
  · simp only [KwAt, kwT] at hv hq
    kw_simp [hv, hq, hr, hr2]
  have hl := kw_n10lit fold subN datG resG a ha v q nd nr (C sd.toNoun srcd) (C sr.toNoun srcr) s src str
  have hrest := fun l => kw_n10rest fold subN datG resG a ha v q nd nr sd sr srcd srcr l s src str
  simp only [KwAt, kwT, Nomm.toNoun] at hv hq hl hrest
  have hn := hrest none
  cases fold <;> simp only [loob, if_true, Bool.false_eq_true, if_false] at hv hq hl hrest hn ⊢
  · kw_simp [hv, hq, hr, hr2, hl, hn]
  rcases hld : lit nd with _ | x <;> simp only [hld] at hl
  · kw_simp [hv, hq, hr, hr2, hl, hn, hld]
  rcases hlr : lit nr with _ | y <;> simp only [hlr] at hl
  · kw_simp [hv, hq, hr, hr2, hl, hn, hld, hlr]
  rcases he : edit? a x y with _ | u <;> simp only [he] at hl
  · kw_simp [hv, hq, hr, hr2, hl, hn, hld, hlr, he]
  · have hs := hrest (some u)
    kw_simp [hv, hq, hr, hr2, hl, hs, hld, hlr, he]

end Cases

/-! ## `[%10 *]` at axis `0`: the model and the pill differ, on no nomm of the analysis

The Hoon's `[%10 *]` case ends in `(edit:pi src.prod.rec p.p.nomm src.prod.don)`,
and `+edit:pi` at axis `0` runs `(cap 0)` unless both provenances are `~`.
The model `knowGo` has `Pi.edit`, total, with the junk value `A 0` there.
So on `[%10 [0 [%0 1]] [%0 1]]` under the unknown subject `[| ~]` (both
operands: sock `[| ~]`, provenance `1`; `+darn:so` returns, both socks being
unknown) the model returns (`knowGo_ten_zero`) and the real `+know` crashes
(`tools/hoon/knowten0.hoon`: `[%p15 %ax0 |]`).  `KwAt (Nomm.n10 0 v q)` is
therefore false in general.

It is no difference on the compiler's nomms: `+fol-loop` never makes a `%10`
at axis `0` (Hoon line 2671, `?:  =(0 a.fol)  [[0+0 dunno |] gen]`; `$nomm`,
line 655, says `p.p != 0`).  The model of `+fol-loop` mirrors that line
(`Shape.op10`; `folLoop_noAx0`, `Ska/DatFacts.lean`), every datum `dat` gives
in a poke has `NoAx0` (`poke_datFacts`, `Ska/KnowMeets.lean`), and `+know`
keeps the axis.  So the trap is linked on the nomms with `NoAx0`
(`kw_trap`); `kw_n10` is the case at an axis of at least `1`. -/

/-- The model's `+know` returns on `[%10 [0 [%0 1]] [%0 1]]` under `[| ~]`,
where the Hoon crashes in `+edit:pi`. -/
theorem knowGo_ten_zero (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) :
    knowGo true dat res (Nomm.n10 0 (Nomm.n0 1) (Nomm.n0 1)) ⟨Sock.dunno, A 1⟩ []
      = some ((Nomm.n10 0 (Nomm.n0 1) (Nomm.n0 1), ⟨Sock.dunno, A 0⟩), []) := by
  have e : Pi.edit (A 1) 0 (A 1) = A 0 := by
    unfold Pi.edit
    rw [Pi.editDown]
    simp
  simp [knowGo, known, Sock.dunno, Ca.all, lit, So.darn, Sock.isNo, e]

/-! ## The trap, by induction on the nomm -/

/-- Every `%10` of the nomm edits at an axis of at least `1`: `NoAx0`
(`Ska/DatFacts.lean`) as a `Bool`. -/
def tenPos : Nomm → Bool
  | Nomm.cons p q => tenPos p && tenPos q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 p q _ => tenPos p && tenPos q
  | Nomm.n3 p => tenPos p
  | Nomm.n4 p => tenPos p
  | Nomm.n5 p q => tenPos p && tenPos q
  | Nomm.n6 p q r => tenPos p && tenPos q && tenPos r
  | Nomm.n7 p q => tenPos p && tenPos q
  | Nomm.n10 a v q => decide (1 ≤ a) && tenPos v && tenPos q
  | Nomm.n11s _ q _ => tenPos q
  | Nomm.n11d _ h q _ => tenPos h && tenPos q
  | Nomm.n12 p q => tenPos p && tenPos q
  | Nomm.mean p _ q _ _ => tenPos p && tenPos q

theorem tenPos_iff_noAx0 (n : Nomm) : tenPos n = true ↔ NoAx0 n := by
  induction n <;> simp_all [tenPos, NoAx0, and_assoc]
  intro _ _
  omega

/-- **The trap of `+know` is `knowGo`** on every nomm with no `%10` at axis
`0` (`NoAx0`: every nomm of the analysis), given that the gates `dat` and
`res` compute the model's functions. -/
theorem kw_trap (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) (subN : Noun)
    (datF : Bell → Option (FDatum FinMap)) (datB datS datC resB resS resC : Noun)
    (hdat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b)))
    (hd : ∀ b, dat b = (datF b).map fun d => d.core)
    (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB = (res b k).map Bell.toNoun) :
    ∀ n : Nomm, NoAx0 n → KwAt fold dat res subN (C datB (C datS datC)) (C resB (C resS resC)) n := by
  intro n
  induction n with
  | cons p q ihp ihq => intro h; exact kw_cons fold dat res subN _ _ p q (ihp h.1) (ihq h.2)
  | n0 p => intro _; exact kw_n0 fold dat res subN _ _ p
  | n1 p => intro _; exact kw_n1 fold dat res subN _ _ p
  | n2 p q info ihp ihq =>
    intro h
    exact kw_n2 fold dat res subN datF datB datS datC resB resS resC hdat hd hres p q info (ihp h.1) (ihq h.2)
  | n3 p ihp => intro h; exact kw_n3 fold dat res subN _ _ p (ihp h)
  | n4 p ihp => intro h; exact kw_n4 fold dat res subN _ _ p (ihp h)
  | n5 p q ihp ihq => intro h; exact kw_n5 fold dat res subN _ _ p q (ihp h.1) (ihq h.2)
  | n6 p q r ihp ihq ihr => intro h; exact kw_n6 fold dat res subN _ _ p q r (ihp h.1) (ihq h.2.1) (ihr h.2.2)
  | n7 p q ihp ihq => intro h; exact kw_n7 fold dat res subN _ _ p q (ihp h.1) (ihq h.2)
  | n10 a v q ihv ihq =>
    intro h
    exact kw_n10 fold dat res subN _ _ a (Nat.pos_of_ne_zero h.1) v q (ihv h.2.1) (ihq h.2.2)
  | n11s tag q body ihq => intro h; exact kw_n11s fold dat res subN _ _ tag q body (ihq h)
  | n11d tag hh q body ihh ihq => intro h; exact kw_n11d fold dat res subN _ _ tag hh q body (ihh h.1) (ihq h.2)
  | n12 p q ihp ihq => intro h; exact kw_n12 fold dat res subN _ _ p q (ihp h.1) (ihq h.2)
  | mean p b q body k ihp ihq =>
    intro h; exact kw_mean fold dat res subN _ resB resS resC hres p b q body k (ihp h.1) (ihq h.2)

/-! ## The gate `+know` -/

set_option maxHeartbeats 2000000 in
/-- **The gate `+know`** slammed on `[nomm sub dat res]`, in `ana`, from the
trap on that nomm: the model's `know` with `fold = &` (the pill's
`bake-mode`), as `[nomm sites]`. -/
theorem know_gate (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) (datG resG : Noun) (n : Nomm)
    (sub : Sock) (hT : KwAt true dat res sub.toNoun datG resG n) :
    nock (C kwBat (C (C n.toNoun (C sub.toNoun (C datG resG))) ana)) kwBat
      = (know true n sub dat res).map fun r => C r.1.toNoun (listN (r.2.map siteN)) := by
  have h := hT sub (A 1) []
  simp only [kwT, loob, if_true, List.map_nil, show listN [] = A 0 from rfl] at h
  rw [congrArg (nock (C kwBat _)) kwBat_eq]
  unfold know
  rcases hr : knowGo true dat res n ⟨sub, A 1⟩ [] with _ | ⟨⟨n', ⟨s', src'⟩⟩, st'⟩ <;> rw [hr] at h
  · simp [nock_exec, h]
  · simp [nock_exec, h, kwOut]

/-! ## The sites of `cur`, in the step of the worklist -/

/-- **The gate `idc`** is the model's `idc`. -/
theorem bg_idc (ctx : Noun) (b : Bell) (k : Sock) :
    nock (C bgIdcBat (C (C b.toNoun k.toNoun) ctx)) bgIdcBat = (idc b k).map Bell.toNoun := by
  rw [bgIdcBat_eq]
  simp [nock_exec, idc]

set_option maxHeartbeats 4000000 in
/-- **`(know nomm:(need (dat cur)) (~(got by bak.st) cur) dat idc)`** in the
step of the worklist, with `rest` and `cur` pushed: the model's `know` on the
nomm of `cur`'s datum under its bake (a crash without a datum or a bake), as
`[nomm sites]`.  `hK`: the trap of `+know` on that nomm (`kw_trap`). -/
theorem bg_sites (restN wb qsN qN stR frN idcS idcC pb gb rootN datB datS datC jetN varsN : Noun)
    (dat : Bell → Option Datum) (datF : Bell → Option (FDatum FinMap))
    (hdat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b)))
    (hd : ∀ b, dat b = (datF b).map fun d => d.core)
    (bak : FinMap Bell Sock) (cur : Bell)
    (hK : ∀ (d : FDatum FinMap) (s : Sock), datF cur = some d → Treap.get bak cur = some s →
      KwAt true dat idc s.toNoun (C datB (C datS datC)) (C bgIdcBat (C idcS idcC)) d.nomm) :
    nock (C restN (C cur.toNoun (bgW wb qsN qN (C (bak.toNoun Sock.toNoun) stR) frN (C bgIdcBat (C idcS idcC)) pb
        (bgG0 gb rootN (C datB (C datS datC)) jetN varsN)))) bgSites
      = ((dat cur).bind fun d => (Treap.get bak cur).bind fun s => know true d.nomm s dat idc).map
          fun r => C r.1.toNoun (listN (r.2.map siteN)) := by
  have hdc := hdat cur
  have hg := FinMap.getF_toNoun Sock.toNoun bak cur
  have hc : (TKey.enc cur : Noun) = C cur.less.toNoun cur.fol := rfl
  rw [hc] at hg
  rw [hd, bgSites_eq]
  simp only [Bell.toNoun] at hdc
  rcases hdf : datF cur with _ | d <;> rw [hdf] at hdc
  · simp [nock_exec, bgW, bgG0, Bell.toNoun, ana_kwArm, kwArm_eq, need.arm_at, need_gate_nil, hdc, unitNoun]
  rcases hb : FinMap.get bak cur with _ | s <;> rw [hb] at hg
  · have hb' : Treap.get bak cur = none := hb
    have hgot := got_gate_nil (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      _ (bak.toNoun Sock.toNoun) hg
    simp [nock_exec, bgW, bgG0, Bell.toNoun, ana_kwArm, kwArm_eq, need.arm_at, hdc, unitNoun, by.arm_at, by_arm,
      by.got.arm_at, got_arm, hgot, hb', FDatum.toNoun]
  · have hb' : Treap.get bak cur = some s := hb
    have hgot := got_gate (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      _ (bak.toNoun Sock.toNoun) s.toNoun hg
    have hk := know_gate dat idc (C datB (C datS datC)) (C bgIdcBat (C idcS idcC)) d.nomm s (hK d s hdf hb')
    simp [nock_exec, bgW, bgG0, Bell.toNoun, ana_kwArm, kwArm_eq, need.arm_at, hdc, unitNoun, by.arm_at, by_arm,
      by.got.arm_at, got_arm, hgot, hb', FDatum.toNoun, FDatum.core, hk]

end Compiler
end Formalization
