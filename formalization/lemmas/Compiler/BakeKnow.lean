import lemmas.Compiler.BakeTouch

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
the sub-nomms.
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
    · cases hsf : safeNomm np <;> rw [hsf] at hs <;> kw_simp [hp, hq, hr, hr2, hs, hsf, lit]
    · kw_simp [hp, hq, hr, hr2, hl, e, h1]

end Cases

end Compiler
end Formalization
