import lemmas.Ska.CompGenClassF
import lemmas.Ska.CompGenClassG

/-!
# The class `NextGCS`: the interfaces of the cons, the closures, the induction

README Gaps 12.39, item 12.  The cons in `NextGCS` from two plumbing
interfaces, each an exact `Prop`:

* `ConsSemPreOf`: `ConsSemPre` (the copy's and the split's root blocks, the
  parts' `AgreeG` from the whole's, the registers) of the cons taken apart
  (`ConsGAt`), from the parts' frames, growth, no re-pointing and `ResG`
  (proved in `CompGenClassI.lean`).
* `FrontsSGConsOf`: the cons's `FrontsSG` from the parts' (`frontSG_consG` at
  every goal label; proved in `CompGenClassJ.lean`).

`closedS_cons_of` assembles the cons from them, with the parts' `MinkEq`
(`GenFrag` gives it, `CompGenClassK.lean`).  `nextGCS_all_of`: the
induction over `GenFrag` in `NextGCS`, from the closures.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

section Ifaces
variable (S Map)

/-- **The plumbing of the cons's sure part**: `ConsSemPre` of the cons taken
apart, from the parts' class facts.  B12: with the first part's half parked
(`pk`), the split's jump is still `+split`'s block and its half the parked
one (`parkedHalf`).  Track B28: nothing asked of the first part's growth or
re-pointing (never read; the parked head may re-point its goal's label). -/
def ConsSemPreOf (lib : Lib) : Prop :=
  ∀ {pk : Bool} {spl : ConsWay} {L : Lazy S} {th : Jmp} {runp runq : CGoalL S → List Nat → CM Map (NextL S)} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S} {Qq Qp : Wit},
    ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np → PremG (Map := Map) L th g0 →
    FrameG (Map := Map) tel (consJq pk spl th g0.bo) Qq gS g2 nq → GrowR gS g2 →
    (∀ a ∈ (entries tel).map Prod.fst, ¬ RepointG gS g2 a) → ResG (Map := Map) tel gS g2 nq.laz →
    FrameG (Map := Map) hed nq.th Qp g2 g3 np → ResG (Map := Map) hed g2 g3 np.laz →
    ConsSemPre (Map := Map) lib spl.K L th (consJq false spl th g0.bo) hed (parkedHalf pk hed) tel g0 gS g2 g3 g1
      nq np nex

/-- **The cons's state-level fronts from the parts'** (track B22: over the
way, `+into`'s too). -/
def FrontsSGConsOf : Prop :=
  ∀ {spl : ConsWay} {L : Lazy S} {th : Jmp} {runp runq : CGoalL S → List Nat → CM Map (NextL S)} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S} {Qq Qp : Wit},
    ConsGAt false spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np → PremG (Map := Map) L th g0 →
    FrameG (Map := Map) tel (consJq false spl th g0.bo) Qq gS g2 nq → GrowR gS g2 →
    (∀ a ∈ (entries tel).map Prod.fst, ¬ RepointG gS g2 a) → ResG (Map := Map) tel gS g2 nq.laz →
    FrontsSG (Map := Map) Qq gS g2 tel nq →
    FrameG (Map := Map) hed nq.th Qp g2 g3 np → GrowR g2 g3 →
    (∀ a ∈ (entries hed).map Prod.fst, ¬ RepointG g2 g3 a) → ResG (Map := Map) hed g2 g3 np.laz →
    FrontsSG (Map := Map) Qp g2 g3 hed np →
    FrontsSG (Map := Map) (consWit spl.K Qp Qq) g0 g1 L nex

/-! ## The closures in `NextGCS` -/

def ClosedSN3 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {f : Noun} {p : Nomm}, GenFrag f p → (∀ P, NextGCS (S := S) (Map := Map) lib N env P f p) →
    ∀ P, NextGCS (S := S) (Map := Map) lib N env P (C (A 3) f) (Nomm.n3 p)

def ClosedSN4 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {f : Noun} {p : Nomm}, GenFrag f p → (∀ P, NextGCS (S := S) (Map := Map) lib N env P f p) →
    ∀ P, NextGCS (S := S) (Map := Map) lib N env P (C (A 4) f) (Nomm.n4 p)

def ClosedSN5 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fp fq : Noun} {p q : Nomm}, GenFrag fp p → GenFrag fq q →
    (∀ P, NextGCS (S := S) (Map := Map) lib N env P fp p) → (∀ P, NextGCS (S := S) (Map := Map) lib N env P fq q) →
    ∀ P, NextGCS (S := S) (Map := Map) lib N env P (n3 (A 5) fp fq) (Nomm.n5 p q)

def ClosedSCons (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fp fq : Noun} {p q : Nomm}, GenFrag fp p → GenFrag fq q →
    (∀ P, NextGCS (S := S) (Map := Map) lib N env P fp p) → (∀ P, NextGCS (S := S) (Map := Map) lib N env P fq q) →
    ∀ P, NextGCS (S := S) (Map := Map) lib N env P (C fp fq) (Nomm.cons p q)

end Ifaces

/-- **The one induction in `NextGCS`, from the closures** (`[0 a]`, `[1 k]`
and `[7 p q]` are proved: `closedS_n0`, `closedS_n1`, `closedS_n7`). -/
theorem nextGCS_all_of {lib : Lib} {N : Needs} {env : CallEnv}
    (h3 : ClosedSN3 S Map lib N env) (h4 : ClosedSN4 S Map lib N env) (h5 : ClosedSN5 S Map lib N env)
    (hc : ClosedSCons S Map lib N env) {f : Noun} {nm : Nomm} (hf : GenFrag f nm) :
    ∀ P, NextGCS (S := S) (Map := Map) lib N env P f nm := by
  induction hf with
  | n0 ha => exact fun P => closedS_n0 lib N env ha (minkEq_n0 lib P _)
  | n1 k => exact fun P => closedS_n1 lib N env (minkEq_n1 lib P k)
  | n3 hp ih => exact h3 hp ih
  | n4 hp ih => exact h4 hp ih
  | n5 hp hq ihp ihq => exact h5 hp hq ihp ihq
  | cons hp hq ihp ihq => exact hc hp hq ihp ihq
  | n7 hp hq ihp ihq => exact fun P => closedS_n7 lib N env (minkC7_seven lib P _ _) (ihp P) (ihq _)

/-! ## The cons, assembled -/

/-- **A binary nomm taken apart, its parts in `NextGCS`** (track B22: the core
of `closedS_cons_of` and of `closedS_ten_of`, over the way: `+split` or
`+into`, the parts pure, the first part's half kept): the two plumbing
interfaces, the parts' `MinkEq`, and `MinkCC` at the way's product. -/
theorem nextGCS_consGAt (lib : Lib) (N : Needs) (env : CallEnv) (HX : ConsSemPreOf S Map lib)
    (HF : FrontsSGConsOf S Map) {spl : ConsWay} {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm}
    (M : MinkCC lib P spl.K f fp fq) (Mp : MinkEq lib P fp p) (Mq : MinkEq lib P fq q)
    (Hp : NextGCS (S := S) (Map := Map) lib N env P fp p)
    (Hq : NextGCS (S := S) (Map := Map) lib N env P fq q)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S}
    {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S}
    (CA : ConsGAt false spl L th (runLC env sup p) (runLC env sup q) region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) :
    ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowR g0 g1 ∧
      (∀ a ∈ (entries L).map Prod.fst, ¬ RepointG g0 g1 a) ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      FrontsSG (Map := Map) Q g0 g1 L nex := by
  have Pq := premG_tel CA G
  obtain ⟨Qq, Rq, Gq, Nq, Resq, FSq⟩ := Hq Pq CA.rq
  have Pp := premG_hed CA G Rq.toFrameG Gq
  obtain ⟨Qp, Rp, Gp, Np, Resp, FSp⟩ := Hp Pp CA.rp
  have d3 : g3.drop = false := Rp.drop.trans (Rq.drop.trans CA.dS)
  have CO := CA.copyOK d3 Resp.lu Resq.lu
  have HA := halvesApart_split CA G
  obtain ⟨RG, LD⟩ := resG_copy Rq.toFrameG Rp.toFrameG Pq Pp Resq Resp HA (CA.halfH G) (CA.halfT G) CA.reS d3
    CA.cp CA.hc CO
  have CP : CopyPreAt (Map := Map) (g3.emitted ⟨[], [], Termin.hop np.th⟩) ((g3.bo, np.laz) :: entries np.laz)
      ((g3.bo, nq.laz) :: entries nq.laz) :=
    cc_copyPreAt_re (emitted_re _ _).symm (copyPreG Rq.toFrameG Rp.toFrameG Pq Pp Resq Resp HA)
  obtain ⟨Fr, GU, NR⟩ := frameG_consG CA G Rq.toFrameG Gq Nq Rp.toFrameG (CA.growS.toR.trans (Gq.trans Gp))
    (fun a ha hr => absurd hr (Np a ha)) Resp.lu Resq.lu (CopyOKL.runAt CO) CP LD
  have X := HX CA G Rq.toFrameG Gq Nq Resq Rp.toFrameG Resp
  obtain ⟨sem, semB, nec⟩ := semCoreG_consG M (Mp.sub fun _ h => h.1) (Mq.sub fun _ h => h.1) Rq Rp (CA.halfH G).goalReg
    (CA.halfT G).goalReg X (consFill_refl _ _ _ _ _ _ _ _ _)
  have FS := HF CA G Rq.toFrameG Gq Nq Resq FSq Rp.toFrameG Gp Np Resp FSp
  refine ⟨consWit spl.K Qp Qq, { toFrameG := Fr, nec := nec, front := ?_, sem := sem, semB := semB }, GU, NR, RG, FS⟩
  intro a ha
  obtain ⟨F, hb, hf⟩ := FS a ha
  refine Or.inl ⟨F, hb, fun cf hcf => ?_⟩
  exact (hf cf hcf).toLG Fr.re (fun r hr => by simp [gsE, NMem] at hr) Fr.dreg
    (fun L' hL' r hr => by obtain ⟨e, he, _, rfl⟩ := mem_suresAt hL'; exact Or.inr ⟨e, he, hr⟩)
    (fun _ h => h.off.elim)

/-- **The cons is in `NextGCS`** when both parts are, at every `P`, given
the two plumbing interfaces and the parts' `MinkEq` (the head's formula a
cell): `nextGCS_consGAt` at `+split`. -/
theorem closedS_cons_of (lib : Lib) (N : Needs) (env : CallEnv) (HX : ConsSemPreOf S Map lib)
    (HF : FrontsSGConsOf S Map) {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm} (hpp : p.pure = true)
    (hqp : q.pure = true) (M : MinkCC lib P consK f fp fq) (Mp : MinkEq lib P fp p) (Mq : MinkEq lib P fq q)
    (Hp : NextGCS (S := S) (Map := Map) lib N env P fp p)
    (Hq : NextGCS (S := S) (Map := Map) lib N env P fq q) :
    NextGCS (S := S) (Map := Map) lib N env P f (Nomm.cons p q) := by
  intro sup region g0 g1 L th nex G h
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk, -⟩ := consGAt_of_run env sup (Or.inl hqp) G h
  obtain rfl := hpk hqp
  rw [runPast_pure env sup hpp] at CA
  exact nextGCS_consGAt lib N env HX HF (spl := ConsWay.split) M Mp Mq Hp Hq CA G

end Comp
end SkaModel
end Formalization
