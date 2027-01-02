import proofs.Link.Analysis.AnaBakePar
import proofs.generated.ArmParts.RegisterFastCut
import proofs.Link.Hoon.SoftTank

/-!
# `+know`, case by case

The trap of the pill's `+know` (`kwTrap`, cut into its cases in
`AnaBakeCut.lean`) against the model `Bake.knowGo` (`proofs/Sound/Analysis/Know.lean`).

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
/-! The declarations are in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-- The subject of the trap of `+know`: `[trap fold sub [sites par] gate]`, the gate
`[kwBat [nomm sub dat res par] ana]` (`resG` is the noun of `res` and of the `par` that the gate was given). -/
def kwT (fold : Bool) (s : Sock) (src : Noun) (st : List Site) (pN nN subN datG resG : Noun) : Noun :=
  C kwTrap (C (loob fold) (C (C s.toNoun src) (C (C (listN (st.map siteN)) pN)
    (C kwBat (C (C nN (C subN (C datG resG))) ana)))))

/-- The noun of a product of the trap, `[[nomm prod] gen]`. -/
def kwOut (r : (Nomm × Anno) × List Site) (pN : Noun) : Noun :=
  C (C r.1.1.toNoun (C r.1.2.sock.toNoun r.1.2.src)) (C (listN (r.2.map siteN)) pN)

/-- The trap of `+know` on the nomm `n` is `knowGo` on `n`, from any subject
sock-anno, any sites and any cache `par`; it leaves some cache. -/
def KwAt (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell)
    (subN datG resG : Noun) (n : Nomm) : Prop :=
  ∀ (s : Sock) (src : Noun) (st : List Site) (p : Par), ∃ p' : Par,
    nock (kwT fold s src st p.1 n.toNoun subN datG resG) kwTrap
      = (knowGo fold dat res n ⟨s, src⟩ st).map fun r => kwOut r p'.1

/-- `KwAt` with the cache that the trap leaves as a function. -/
theorem KwAt.fn {fold : Bool} {dat : Bell → Option Datum} {res : Bell → Sock → Option Bell} {subN datG resG : Noun}
    {n : Nomm} (h : KwAt fold dat res subN datG resG n) :
    ∃ P : Sock → Noun → List Site → Par → Par, ∀ s src st p,
      nock (kwT fold s src st p.1 n.toNoun subN datG resG) kwTrap
        = (knowGo fold dat res n ⟨s, src⟩ st).map fun r => kwOut r (P s src st p).1 :=
  ⟨fun s src st p => (h s src st p).choose, fun s src st p => (h s src st p).choose_spec⟩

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
theorem kw_dispatch (fold : Bool) (s : Sock) (src : Noun) (st : List Site) (pN subN datG resG : Noun) (n : Nomm) :
    nock (kwT fold s src st pN n.toNoun subN datG resG) kwTrap
      = nock (kwT fold s src st pN n.toNoun subN datG resG) (kwPart n) := by
  rw [congrArg (nock (kwT fold s src st pN n.toNoun subN datG resG)) kwTrap_eq]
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
    exact ite_eq_right fun h => nomm_toNoun_ne_atom p 1 h.symm
  | _ => exact Or.inr ⟨rfl, _, _, rfl, by simp [eqCode, Tag.mean]⟩

/-- A test that `hfTags` reads (a tree of `[6 x [1 0] y]` over leaves `[5 [1 t] [0 ax]]`), on any subject that holds
the tag at `ax`: is the tag among the leaves?  The order of the leaves and the nesting of the tree do not matter. -/
theorem hf_tags_run (S : Noun) (ax tag : Nat) (h : slot? ax S = some (A tag)) (f : Noun) :
    ∀ l, hfTags ax f = some l → nock S f = some (loob (decide (tag ∈ l))) := by
  fun_induction hfTags ax f <;> intro l' hl
  case case1 t =>
    cases hl
    show nock S (C (A 5) (C (C (A 1) (A t)) (C (A 0) (A ax)))) = _
    by_cases e : t = tag
    · simp [nock_exec, h, eqCode_atom, e, loob]
    · have e' : ¬ tag = t := fun x => e x.symm
      simp [nock_exec, h, eqCode_atom, e, e', loob]
  case case3 x y l r hy hx ihx ihy =>
    cases hl
    show nock S (C (A 6) (C x (C (C (A 1) (A 0)) y))) = _
    rw [nock_op6, ihx l hx]
    by_cases e : tag ∈ l
    · simp [nock_exec, e, loob]
    · simp [nock_exec, e, loob, ihy r hy]
  all_goals cases hl

/-- `hfList` lists the tags of the model's `hintFree`. -/
theorem hfList_mem (tag : Nat) : tag ∈ hfList ↔ hintFree tag = true := by
  simp [hfList, hintFree, hintSafe, stopTag, or_assoc]

/-- **The test `?=(hint-free tag)`** on any subject that holds the tag at `ax`: any formula that tests the tag for
the tags of `hint-free` (`hfSame`; the pill's two are `kwHfS_tags`, `kwHfD_tags`). -/
theorem hf_run (S f : Noun) (ax tag : Nat) (hf : hfSame ax f = true) (h : slot? ax S = some (A tag)) :
    nock S f = some (loob (hintFree tag)) := by
  unfold hfSame at hf
  cases hl : hfTags ax f with
  | none => rw [hl] at hf; cases hf
  | some l =>
    rw [hl] at hf
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hf
    have hm : tag ∈ l ↔ hintFree tag = true :=
      ⟨fun m => (hfList_mem tag).1 (hf.1 tag m), fun m => hf.2 tag ((hfList_mem tag).2 m)⟩
    rw [hf_tags_run S ax tag h f l hl]
    cases hb : hintFree tag <;> simp [hm, hb]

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
  intro s src st pc
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN1 = _
  refine ⟨pc, ?_⟩
  rw [kwN1_eq]
  kw_simp [knowGo]

set_option maxHeartbeats 2000000 in
/-- **`[%12 *]`**: both operands, no fold. -/
theorem kw_n12 (p q : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.n12 p q) := by
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN12 = _
  rw [kwN12_eq]
  simp only [kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hq, hr, hr2]
  refine ⟨Pq s src stp (Pp s src st pc), ?_⟩
  · kw_simp [hp, hq, hr, hr2]

set_option maxHeartbeats 4000000 in
/-- **`[%3 *]`**: the cell test of a fully known, safely computed operand is a literal. -/
theorem kw_n3 (p : Nomm) (hp : KwAt fold dat res subN datG resG p) :
    KwAt fold dat res subN datG resG (Nomm.n3 p) := by
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN3 = _
  rw [kwN3_eq]
  simp only [kwT] at hp
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  refine ⟨Pp s src st pc, ?_⟩
  have hs := safe_nomm_gate ana np
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hp ⊢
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
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN4 = _
  rw [kwN4_eq]
  simp only [kwT] at hp
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  refine ⟨Pp s src st pc, ?_⟩
  have hs := safe_nomm_gate ana np
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hp ⊢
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
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN7 = _
  rw [kwN7_eq]
  simp only [kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨sp, srcp⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hq, hr, hr2]
  refine ⟨Pq sp srcp stp (Pp s src st pc), ?_⟩
  have hs := safe_nomm_gate ana np
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hp hq ⊢
  · kw_simp [hp, hq, hr, hr2]
  · rcases lit_cases nq with ⟨x, rfl⟩ | ⟨hl, a, b, e, h1⟩
    · cases hsf : safeNomm np <;> rw [hsf] at hs <;> kw_simp [hp, hq, hr, hr2, hs, hsf, lit_n1]
    · kw_simp [hp, hq, hr, hr2, hl, e, h1]

set_option maxHeartbeats 4000000 in
/-- **`[%11 @ *]`**: a static hint; a literal under a hint that it can drop is the literal. -/
theorem kw_n11s (tag : Nat) (q : Nomm) (body : Noun) (hq : KwAt fold dat res subN datG resG q) :
    KwAt fold dat res subN datG resG (Nomm.n11s tag q body) := by
  intro s src st pc
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN11s = _
  rw [kwN11s_eq]
  simp only [kwT] at hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res q ⟨s, src⟩ st with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hq, hr]
  refine ⟨Pq s src st pc, ?_⟩
  have hh := fun S => hf_run S kwHfS 2034 tag kwHfS_tags
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hq ⊢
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
  intro s src st pc
  obtain ⟨Pq, hq⟩ := hq.fn
  obtain ⟨Ph, hh'⟩ := hh'.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN11d = _
  rw [kwN11d_eq]
  simp only [kwT] at hh' hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res h ⟨s, src⟩ st with _ | ⟨⟨nh, ⟨sh, srch⟩⟩, sth⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hh', hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ sth with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hh', hq, hr, hr2]
  refine ⟨Pq s src sth (Ph s src st pc), ?_⟩
  have hh := fun S => hf_run S kwHfD 8164 tag kwHfD_tags
  have hs := safe_nomm_gate ana nh
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hh' hq ⊢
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
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwCons = _
  rw [kwCons_eq]
  simp only [kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hq, hr, hr2]
  refine ⟨Pq s src stp (Pp s src st pc), ?_⟩
  have hk := so_knit_pill sp sq
  have hc := pi_cons_gate (C pi.battery lib) srcp srcq
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hp hq ⊢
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
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN5 = _
  rw [kwN5_eq]
  simp only [kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hq, hr, hr2]
  refine ⟨Pq s src stp (Pp s src st pc), ?_⟩
  have hsp := safe_nomm_gate ana np
  have hsq := safe_nomm_gate ana nq
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hp hq ⊢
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
  · have h5 : eqCode dp dq = A 1 := by unfold eqCode; exact ite_eq_right hd
    kw_simp [hp, hq, hr, hr2, hap, hallp, hsp, hsfp, haq, hallq, hsq, hsfq, h5, hd]

set_option maxHeartbeats 4000000 in
/-- The end of the case `[%0 *]`, with the product `prod` of the read
pushed: the read of a fully known part is a literal. -/
theorem kw_n0fold (p : Nat) (s2 : Sock) (src2 : Noun) (s : Sock) (src : Noun) (st : List Site) (pN : Noun) :
    nock (C (C s2.toNoun src2) (kwT fold s src st pN (C (A 0) (A p)) subN datG resG)) kwN0Fold
      = some (kwOut (match fold, known s2 with
          | true, some d => ((Nomm.n1 d, ⟨s2, A 0⟩), st)
          | _, _ => ((Nomm.n0 p, ⟨s2, src2⟩), st)) pN) := by
  rw [kwN0Fold_eq]
  cases fold <;> simp only [kwT, loob, ite_true, Bool.false_eq_true, ite_false]
  · kw_simp []
  · rcases s2 with _ | ⟨c, d⟩
    · kw_simp []
    have ha := ca_all_gate (C ca.battery lib) c
    cases hall : Ca.all c <;> rw [hall] at ha <;> kw_simp [ha, hall]

set_option maxHeartbeats 4000000 in
/-- **`[%0 *]`**: a read; of a fully known part, a literal. -/
theorem kw_n0 (p : Nat) : KwAt fold dat res subN datG resG (Nomm.n0 p) := by
  intro s src st pc
  rw [kw_dispatch]
  refine ⟨pc, ?_⟩
  show nock _ kwN0 = _
  rw [kwN0_eq]
  have hf := fun s2 src2 => kw_n0fold fold subN datG resG p s2 src2 s src st pc.1
  simp only [knowGo]
  by_cases h0 : p = 0
  · subst h0
    kw_simp [eqCode_atom]
  have h0' : ¬ (0 = p) := fun e => h0 e.symm
  rw [ite_eq_right h0]
  by_cases h1 : p = 1
  · subst h1
    have hf1 := hf s src
    simp only [kwT] at hf1
    cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hf1
    · kw_simp [eqCode_atom, hf1]
    · rcases s with _ | ⟨c, d⟩ <;> simp only [sock_void_toNoun, sock_toNoun_mk, Tag.void] at hf1
      · kw_simp [eqCode_atom, hf1]
      · cases hall : Ca.all c <;> kw_simp [eqCode_atom, hf1, hall]
  · have h1' : ¬ (1 = p) := fun e => h1 e.symm
    rw [ite_eq_right h1]
    have hpull := so_pull_pill s p
    have hslot := pi_slot_pill src p (by omega)
    rcases hpl : So.pull s p with _ | s2 <;> rw [hpl] at hpull
    · kw_simp [eqCode_atom, h0', h1', so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, hpull, hpl, pi.lib.arm_at,
        pi_lib_arm, pi.slot.arm_at, pi_slot_arm, hslot]
    have hf2 := hf s2 (Pi.slot src p)
    simp only [kwT] at hf2
    cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hf2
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
    (np : Nomm) (sp : Sock) (srcp : Noun) (s : Sock) (src : Noun) (stp : List Site) (pc : Par) : ∃ pg : Par,
    nock (C (C np.toNoun (C sp.toNoun srcp)) (kwT fold s src stp pc.1 (Nomm.n6 p q r).toNoun subN datG resG)) kwN6Gen
      = ((knowGo fold dat res q ⟨s, src⟩ stp).bind fun qq =>
          (knowGo fold dat res r ⟨s, src⟩ qq.2).map fun rr =>
            ((Nomm.n6 np qq.1.1 rr.1.1, doubleInt qq.1.2 rr.1.2), rr.2)).map fun r => kwOut r pg.1 := by
  obtain ⟨Pq, hq⟩ := hq.fn
  obtain ⟨Pr, hr'⟩ := hr'.fn
  rw [kwN6Gen_eq]
  simp only [kwT] at hq hr'
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hq, hr2]
  rcases hr3 : knowGo fold dat res r ⟨s, src⟩ stq with _ | ⟨⟨nr, ⟨sr, srcr⟩⟩, str⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hq, hr', hr2, hr3]
  refine ⟨Pr s src stq (Pq s src stp pc), ?_⟩
  have hd := double_int_pill ⟨sq, srcq⟩ ⟨sr, srcr⟩
  simp only [Anno.toNoun] at hd
  kw_simp [hq, hr', hr2, hr3, double_int.arm_at, double_int_arm, hd]

set_option maxHeartbeats 8000000 in
/-- **`[%6 *]`**: under a fully known, safely computed condition `0` or `1`,
the branch taken; otherwise both. -/
theorem kw_n6 (p q r : Nomm) (hp : KwAt fold dat res subN datG resG p) (hq : KwAt fold dat res subN datG resG q)
    (hr' : KwAt fold dat res subN datG resG r) : KwAt fold dat res subN datG resG (Nomm.n6 p q r) := by
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  have hq0 := hq
  have hr0 := hr'
  obtain ⟨Pq, hq⟩ := hq.fn
  obtain ⟨Pr, hr'⟩ := hr'.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN6 = _
  rw [kwN6_eq]
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    simp only [kwT] at hp
    kw_simp [hp, hr]
  obtain ⟨pg, hg⟩ := kw_n6gen fold dat res subN datG resG p q r hq0 hr0 np sp srcp s src stp (Pp s src st pc)
  have hs := safe_nomm_gate ana np
  simp only [kwT, Nomm.toNoun] at hp hq hr' hg
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hp hq hr' hg ⊢
  · refine ⟨pg, ?_⟩
    kw_simp [hp, hr, hg]
  rcases sp with _ | ⟨c, d⟩ <;> simp only [sock_void_toNoun, sock_toNoun_mk, Tag.void] at hg
  · refine ⟨pg, ?_⟩
    kw_simp [hp, hr, hg]
  have ha := ca_all_gate (C ca.battery lib) c
  cases hall : Ca.all c <;> rw [hall] at ha
  · refine ⟨pg, ?_⟩
    kw_simp [hp, hr, hg, ha, hall]
  cases hsf : safeNomm np <;> rw [hsf] at hs
  · refine ⟨pg, ?_⟩
    kw_simp [hp, hr, hg, ha, hall, hs, hsf]
  rcases d with a | ⟨x, y⟩
  · rcases a with _ | _ | a
    · refine ⟨Pq s src stp (Pp s src st pc), ?_⟩
      kw_simp [hp, hq, hr, hg, ha, hall, hs, hsf, eqCode_atom]
    · refine ⟨Pr s src stp (Pp s src st pc), ?_⟩
      kw_simp [hp, hr', hr, hg, ha, hall, hs, hsf, eqCode_atom]
    · refine ⟨pg, ?_⟩
      kw_simp [hp, hr, hg, ha, hall, hs, hsf, eqCode_atom]
  · refine ⟨pg, ?_⟩
    kw_simp [hp, hr, hg, ha, hall, hs, hsf, eqCode]

set_option maxHeartbeats 4000000 in
/-- **`[%mean *]`**: the call of the hint is a site; `res` names its variant. -/
theorem kw_mean (resB resS resC pG : Noun) (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB
      = (res b k).map Bell.toNoun) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun)
    (hp : KwAt fold dat res subN datG (C (C resB (C resS resC)) pG) p)
    (hq : KwAt fold dat res subN datG (C (C resB (C resS resC)) pG) q) :
    KwAt fold dat res subN datG (C (C resB (C resS resC)) pG) (Nomm.mean p b q body k) := by
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwMean = _
  rw [kwMean_eq]
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    simp only [kwT] at hp
    kw_simp [hp, hr]
  have hv := hres b sp
  have hq2 : nock (C kwTrap (C (loob fold) (C (C s.toNoun src) (C (C (C (C b.toNoun sp.toNoun) (listN (stp.map siteN)))
      (Pp s src st pc).1) (C kwBat (C (C q.toNoun (C subN (C datG (C (C resB (C resS resC)) pG)))) ana)))))) kwTrap
      = (knowGo fold dat res q ⟨s, src⟩ ((b, sp) :: stp)).map fun r =>
          kwOut r (Pq s src ((b, sp) :: stp) (Pp s src st pc)).1 := hq s src ((b, sp) :: stp) (Pp s src st pc)
  simp only [kwT] at hp
  rcases hrs : res b sp with _ | v <;> rw [hrs] at hv
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr, hv, hrs]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ ((b, sp) :: stp) with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩ <;> rw [hr2] at hq2
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr, hv, hrs, hq2, hr2]
  refine ⟨Pq s src ((b, sp) :: stp) (Pp s src st pc), ?_⟩
  · kw_simp [hp, hr, hv, hrs, hq2, hr2, Tag.mean]

set_option maxHeartbeats 4000000 in
/-- **The product of a call with a value `v`** (`+ev` ended in part there), in the case `[%2 *]` with the callee's
datum, `k` and the operands pushed: from the cache, or by `+sock-of` and `+spring-of`, and then kept. -/
theorem kw_n2val (v : EvVal) (hn : v.NoAx0) (k : Sock) (src : Noun) (p : Par) :
    ∃ (a : Anno) (p' : Par), siteProd none (some v) k src = some a ∧ ∀ S : Noun,
      slot? 0xffcff S = some v.toNoun → slot? 6 S = some k.toNoun → slot? 123 S = some src →
      slot? 1021 S = some p.1 → slot? 2047 S = some ana → nock S kwN2Val = some (C a.toNoun p'.1) := by
  obtain ⟨s, hs⟩ := evSockOf_some k v hn
  have ha : siteProd none (some v) k src = some ⟨s, Pi.compose (evSpringOf v) src⟩ := by
    simp only [siteProd, hs, Option.map_some]
  have hmg := mug_layer2 (C v.toNoun (C k.toNoun src))
  rcases par_get p v k src with hg | ⟨a, ha', hg⟩
  · obtain ⟨p', hp⟩ := par_put p v k src _ ha
    refine ⟨_, p', ha, fun S h1 h2 h3 h5 h6 => ?_⟩
    simp only [Anno.toNoun] at hp
    have hso := sock_of_gate
    have hsp := spring_of_gate
    have hcm := pi_compose_pill (evSpringOf v) src
    have h7 : slot? 8191 S = some lib := by
      have := slot_spine (k := 2047) (r := 1) (by omega) (by omega) (show slot? 2047 S = slot? 1 ana by rw [h6]; rfl) 2
      simpa using this.trans (by kernel_rfl)
    have h4 : slot? 0x7fffff S = some layer2 := by
      have := slot_spine (k := 2047) (r := 1) (by omega) (by omega) (show slot? 2047 S = slot? 1 ana by rw [h6]; rfl) 12
      simpa using this.trans (by kernel_rfl)
    rw [kwN2Val_eq]
    simp [nock_exec, h1, h2, h3, h4, h5, h6, h7, Pill.mug.arm_at, hmg, by.arm_at, by_arm, by.get.arm_at, get_arm, hg,
      by.put.arm_at, put_arm, hp, ev_at, ev_arm, sockOf_at, sockOf_arm, springOf_at, springOf_arm, hso, hsp, hs,
      pi.lib.arm_at, pi_lib_arm, pi.compose.arm_at, pi_compose_arm, hcm, Anno.toNoun]
  · refine ⟨a, p, ha', fun S h1 h2 h3 h5 h6 => ?_⟩
    have h4 : slot? 0x7fffff S = some layer2 := by
      have := slot_spine (k := 2047) (r := 1) (by omega) (by omega) (show slot? 2047 S = slot? 1 ana by rw [h6]; rfl) 12
      simpa using this.trans (by kernel_rfl)
    rw [kwN2Val_eq]
    simp [nock_exec, h1, h2, h3, h4, h5, h6, Pill.mug.arm_at, hmg, by.arm_at, by_arm, by.get.arm_at, get_arm, hg]

set_option maxHeartbeats 8000000 in
/-- **`[%2 *]`**: a direct call is a site; `res` names its variant.  Its product is what `+ev` found (`kw_n2val`), or the
callee's, patched for what the site knows (`dat`).  The info of the folded nomm is `[v k.u.info.nomm k e]`: the variant,
the memo key as it was, the sock `k` of the site's subject in place of the old one, and the value as it was. -/
theorem kw_n2 (datF : Bell → Option (FDatum FinMap)) (datB datS datC resB resS resC pG : Noun)
    (hdat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b)))
    (hd : ∀ b, dat b = (datF b).map fun d => d.core)
    (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB = (res b k).map Bell.toNoun)
    (p q : Nomm) (info : Option (Bell × Option Noun × SiteK)) (hi : SiteNoAx0 info)
    (hp : KwAt fold dat res subN (C datB (C datS datC)) (C (C resB (C resS resC)) pG) p)
    (hq : KwAt fold dat res subN (C datB (C datS datC)) (C (C resB (C resS resC)) pG) q) :
    KwAt fold dat res subN (C datB (C datS datC)) (C (C resB (C resS resC)) pG) (Nomm.n2 p q info) := by
  intro s src st pc
  obtain ⟨Pp, hp⟩ := hp.fn
  obtain ⟨Pq, hq⟩ := hq.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN2 = _
  rw [kwN2_eq]
  simp only [kwT] at hp hq
  simp only [knowGo]
  rcases hr : knowGo fold dat res p ⟨s, src⟩ st with _ | ⟨⟨np, ⟨sp, srcp⟩⟩, stp⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ stp with _ | ⟨⟨nq, ⟨sq, srcq⟩⟩, stq⟩
  · refine ⟨pc, ?_⟩
    kw_simp [hp, hq, hr, hr2]
  rcases info with _ | ⟨b, mk, ⟨k0, e⟩⟩
  · refine ⟨Pq s src stp (Pp s src st pc), ?_⟩
    kw_simp [hp, hq, hr, hr2, unitNoun]
  have hv := hres b sp
  have hdb := hdat b
  rcases e with _ | v
  · refine ⟨Pq s src stp (Pp s src st pc), ?_⟩
    rcases hdf : datF b with _ | d <;> rw [hdf] at hdb
    · rcases hrs : res b sp with _ | v <;> rw [hrs] at hv <;>
        kw_simp [hp, hq, hr, hr2, unitNoun, siteProd, hv, hrs, hdb, hd, hdf, siteN]
    · have hpp := patch_prod_pill d.prod d.map sp
      have hcm := pi_compose_pill (patchProd d.prod d.map sp).src srcp
      simp only [Anno.toNoun] at hpp
      rcases hrs : res b sp with _ | v <;> rw [hrs] at hv <;>
        kw_simp [hp, hq, hr, hr2, unitNoun, siteProd, hv, hrs, hdb, hd, hdf, FDatum.toNoun, FDatum.core,
          patch_prod.arm_at, patch_prod_arm, hpp, pi.lib.arm_at, pi_lib_arm, pi.compose.arm_at, pi_compose_arm, hcm, siteN]
  · obtain ⟨a, p', ha, hval⟩ := kw_n2val v (hi _ rfl v rfl) sp srcp (Pq s src stp (Pp s src st pc))
    have ha' : siteProd (dat b) (some v) sp srcp = some a := ha
    refine ⟨p', ?_⟩
    rcases hdf : datF b with _ | d <;> rw [hdf] at hdb <;> rcases hrs : res b sp with _ | w <;> rw [hrs] at hv <;>
      kw_simp [hp, hq, hr, hr2, unitNoun, ha', hv, hrs, hdb, hval, siteN, Anno.toNoun]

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
  simp only [mink_exec, kwMoleTrap_eq, nock_exec, h0, ite_false]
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
theorem kw_n10lit (a : Nat) (ha : 1 ≤ a) (v q nd nr : Nomm) (pd pr : Noun) (s : Sock) (src : Noun) (st : List Site) (pN : Noun) :
    nock (C (C nr.toNoun pr) (C (C nd.toNoun pd) (kwT fold s src st pN (Nomm.n10 a v q).toNoun subN datG resG))) kwN10Lit
      = some (unitN (match fold, lit nd, lit nr with
          | true, some x, some y => edit? a x y
          | _, _, _ => none)) := by
  rw [kwN10Lit_eq]
  cases fold <;> simp only [kwT, loob, ite_true, Bool.false_eq_true, ite_false]
  · kw_simp [unitN]
  · rcases lit_cases nd with ⟨x, rfl⟩ | ⟨hl, a1, b1, e, h1⟩
    · rcases lit_cases nr with ⟨y, rfl⟩ | ⟨hl2, a2, b2, e2, h2⟩
      · have ht := fun (lib : Lib) gul t => kw_moleTrap lib gul t a ha x y pd pr kwTrap (A 0) (C s.toNoun src)
          (C (listN (st.map siteN)) pN) kwBat (C subN (C datG resG)) v.toNoun q.toNoun
        have hl4 : slot? 0x7ffff (C (C (C (A 1) y) pr) (C (C (C (A 1) x) pd) (C kwTrap (C (A 0) (C (C s.toNoun src)
            (C (C (listN (st.map siteN)) pN) (C kwBat (C (C (C (A 10) (C (C (A a) v.toNoun) q.toNoun))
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
    (s : Sock) (src : Noun) (st : List Site) (pN : Noun) :
    nock (C (unitN l) (C (C nr.toNoun (C sr.toNoun srcr)) (C (C nd.toNoun (C sd.toNoun srcd))
        (kwT fold s src st pN (Nomm.n10 a v q).toNoun subN datG resG)))) kwN10Rest
      = (match l with
          | some u => some ((Nomm.n1 u, litAnno u), st)
          | none => (So.darn sr a sd).map fun s' =>
              ((Nomm.n10 a nd nr, (⟨s', Pi.edit srcr a srcd⟩ : Anno)), st)).map fun r => kwOut r pN := by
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
  intro s src st pc
  obtain ⟨Pq, hq⟩ := hq.fn
  obtain ⟨Pv, hv⟩ := hv.fn
  rw [kw_dispatch]
  show ∃ _ : Par, nock _ kwN10 = _
  rw [kwN10_eq]
  have hdk : ∀ (rs ds : Sock) (rp dp : Noun), darnK rs rp a ds dp = So.darn rs a ds :=
    fun rs ds rp dp => darnK_of_ne rs ds rp dp (Nat.pos_iff_ne_zero.mp ha)
  simp only [knowGo, hdk]
  rcases hr : knowGo fold dat res v ⟨s, src⟩ st with _ | ⟨⟨nd, ⟨sd, srcd⟩⟩, std⟩
  · refine ⟨pc, ?_⟩
    simp only [kwT] at hv
    kw_simp [hv, hr]
  rcases hr2 : knowGo fold dat res q ⟨s, src⟩ std with _ | ⟨⟨nr, ⟨sr, srcr⟩⟩, str⟩
  · refine ⟨pc, ?_⟩
    simp only [kwT] at hv hq
    kw_simp [hv, hq, hr, hr2]
  refine ⟨Pq s src std (Pv s src st pc), ?_⟩
  have hl := kw_n10lit fold subN datG resG a ha v q nd nr (C sd.toNoun srcd) (C sr.toNoun srcr) s src str
    (Pq s src std (Pv s src st pc)).1
  have hrest := fun l => kw_n10rest fold subN datG resG a ha v q nd nr sd sr srcd srcr l s src str
    (Pq s src std (Pv s src st pc)).1
  simp only [kwT, Nomm.toNoun] at hv hq hl hrest
  have hn := hrest none
  cases fold <;> simp only [loob, ite_true, Bool.false_eq_true, ite_false] at hv hq hl hrest hn ⊢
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

/-! ## `[%10 *]` at axis `0`

The Hoon's `[%10 *]` case ends in `(edit:pi src.prod.rec p.p.nomm src.prod.don)`,
and `+edit:pi` at axis `0` runs `(cap 0)` unless both provenances are `~`.
The model `knowGo` follows it there by the guard `Bake.darnK`.  The case is linked here at an axis of at least `1` only
(`kw_n10`), which is every `%10` of the analysis: `+fol-loop` never makes a
`%10` at axis `0` (`$nomm` says `p.p != 0`; `folLoop_noAx0`,
`proofs/Sound/Analysis/DatFacts.lean`), every datum `dat` gives in a poke has `NoAx0`
(`poke_datFacts`, `proofs/Sound/Analysis/KnowMeets.lean`), and `+know` keeps the axis.  So the
trap is linked on the nomms with `NoAx0` (`kw_trap`). -/

/-! ## The trap, by induction on the nomm -/

/-- **The trap of `+know` is `knowGo`** on every nomm with no `%10` at axis
`0` (`NoAx0`: every nomm of the analysis), given that the gates `dat` and
`res` compute the model's functions. -/
theorem kw_trap (fold : Bool) (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) (subN : Noun)
    (datF : Bell → Option (FDatum FinMap)) (datB datS datC resB resS resC pG : Noun)
    (hdat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b)))
    (hd : ∀ b, dat b = (datF b).map fun d => d.core)
    (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB = (res b k).map Bell.toNoun) :
    ∀ n : Nomm, NoAx0 n → KwAt fold dat res subN (C datB (C datS datC)) (C (C resB (C resS resC)) pG) n := by
  intro n
  induction n with
  | cons p q ihp ihq => intro h; exact kw_cons fold dat res subN _ _ p q (ihp h.1) (ihq h.2)
  | n0 p => intro _; exact kw_n0 fold dat res subN _ _ p
  | n1 p => intro _; exact kw_n1 fold dat res subN _ _ p
  | n2 p q info ihp ihq =>
    intro h
    exact kw_n2 fold dat res subN datF datB datS datC resB resS resC pG hdat hd hres p q info h.2.2 (ihp h.1)
      (ihq h.2.1)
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
    intro h; exact kw_mean fold dat res subN _ resB resS resC pG hres p b q body k (ihp h.1) (ihq h.2)

/-! ## The gate `+know` -/

set_option maxHeartbeats 2000000 in
/-- **The gate `+know`** slammed on `[nomm sub dat res par]`, in `ana`, from the
trap on that nomm: the model's `know` with `fold = &` (the pill's
`bake-mode`), as `[nomm sites par]` with some cache `par`. -/
theorem know_gate (dat : Bell → Option Datum) (res : Bell → Sock → Option Bell) (datG resG : Noun) (n : Nomm)
    (sub : Sock) (p : Par) (hT : KwAt true dat res sub.toNoun datG (C resG p.1) n) : ∃ p' : Par,
    nock (C kwBat (C (C n.toNoun (C sub.toNoun (C datG (C resG p.1)))) ana)) kwBat
      = (know true n sub dat res).map fun r => C r.1.toNoun (C (listN (r.2.map siteN)) p'.1) := by
  obtain ⟨p', h⟩ := hT sub (A 1) [] p
  refine ⟨p', ?_⟩
  simp only [kwT, loob, ite_true, List.map_nil, show listN [] = A 0 from rfl] at h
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
`[sites par]` with some cache `par`.  `hK`: the trap of `+know` on that nomm (`kw_trap`). -/
theorem bg_sites (restN wb qsN qN s1 s2 s3 s4 s5 frN idcS idcC pb gb rootN datB datS datC jetN varsN : Noun)
    (dat : Bell → Option Datum) (datF : Bell → Option (FDatum FinMap))
    (hdat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b)))
    (hd : ∀ b, dat b = (datF b).map fun d => d.core)
    (bak : FinMap Bell Sock) (cur : Bell) (p : Par)
    (hK : ∀ (d : FDatum FinMap) (s : Sock), datF cur = some d → Treap.get bak cur = some s →
      KwAt true dat idc s.toNoun (C datB (C datS datC)) (C (C bgIdcBat (C idcS idcC)) p.1) d.nomm) : ∃ p' : Par,
    nock (C restN (C cur.toNoun (bgW wb qsN qN (C (bak.toNoun Sock.toNoun)
        (C s1 (C s2 (C s3 (C s4 (C s5 p.1)))))) frN (C bgIdcBat (C idcS idcC)) pb
        (bgG0 gb rootN (C datB (C datS datC)) jetN varsN)))) bgSites
      = ((dat cur).bind fun d => (Treap.get bak cur).bind fun s => know true d.nomm s dat idc).map
          fun r => C (listN (r.2.map siteN)) p'.1 := by
  have hdc := hdat cur
  have hg := FinMap.getF_toNoun Sock.toNoun bak cur
  have hc : (TKey.enc cur : Noun) = C cur.less.toNoun cur.fol := rfl
  rw [hc] at hg
  rw [hd, bgSites_eq]
  simp only [Bell.toNoun] at hdc
  rcases hdf : datF cur with _ | d <;> rw [hdf] at hdc
  · refine ⟨p, ?_⟩
    simp [nock_exec, bgW, bgG0, Bell.toNoun, ana_kwArm, kwArm_eq, need.arm_at, need_gate_nil, hdc, unitNoun]
  rcases hb : FinMap.get bak cur with _ | s <;> rw [hb] at hg
  · have hb' : Treap.get bak cur = none := hb
    have hgot := got_gate_nil (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      _ (bak.toNoun Sock.toNoun) hg
    refine ⟨p, ?_⟩
    simp [nock_exec, bgW, bgG0, Bell.toNoun, ana_kwArm, kwArm_eq, need.arm_at, hdc, unitNoun, by.arm_at, by_arm,
      by.got.arm_at, got_arm, hgot, hb', FDatum.toNoun]
  · have hb' : Treap.get bak cur = some s := hb
    have hgot := got_gate (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      _ (bak.toNoun Sock.toNoun) s.toNoun hg
    obtain ⟨p', hk⟩ := know_gate dat idc (C datB (C datS datC)) (C bgIdcBat (C idcS idcC)) d.nomm s p (hK d s hdf hb')
    refine ⟨p', ?_⟩
    rcases hkn : know true d.nomm s dat idc with _ | r <;> rw [hkn] at hk <;>
      simp [nock_exec, bgW, bgG0, Bell.toNoun, ana_kwArm, kwArm_eq, need.arm_at, hdc, unitNoun, by.arm_at, by_arm,
        by.got.arm_at, got_arm, hgot, hb', FDatum.toNoun, FDatum.core, hk, hkn]

end AnaR
end Compiler
end Formalization
