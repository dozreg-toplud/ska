import proofs.Sound.Compile.FinGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Tools for (COERCE): a run from another store, and one form for requests apart in their registers

* section 1, `RunS_prep2`: `RunS_prep` (`proofs/Sound/Run/RunEquiv.lean`) with the code side started from another
  store (the proof is the proof of `RunS_prep`; `runSoft_tail_prep` takes the two stores already);
* section 2, `glue`: ONE form for requests that are apart in their registers, each of which has its own form
  (`CoerceSim` wants one form for the requests of the need; the gate law gives one per entry).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

section blurGen
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! ## 1. `RunS_prep` from another store -/

/-- **`RunS_prep` with the code side started from the store `m'`** (the store of the world on the reference side):
the entry at `o` relates the requests honoured on the store of the world to the ops run from `m'`.  `hKp`: the ops
in front end plain (none is an `%rtl` that would read the product of a call in front of them). -/
theorem RunS_prep2 {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole) (hKp : ∀ x, endsPlain (K x) = true)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp)
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hK : ∀ x e, HoonMap.get s.soft x = some e → K x = [])
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (m' : Regs) (L L' : List Req)
    (hlab : labsU s (L' ++ w.frames) = labsU s (L ++ w.frames))
    (hreg : ∀ q ∈ labs s (L ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hE : ∀ x, x ≠ o → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      m' ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) ⟨w.O, w.st, m', w.frames, w.trace⟩ s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prep hP (fun x => x < s.g.bo ∧ rank x < rank o) K o (fun x _ => hKp x) bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (by rw [hsoft]; exact hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ w.st w.store m' w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx st tr a a' hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) st tr a a' hA hp
  · intro x hx
    exact hookOK_of hok (Nat.le_refl _) hP _ K w.O gul
      (fun y _ => by rw [hsoft]) hcond (fun y e _ he => hK y e he)
      (fun y e _ _ => by rw [pend_sofp hsofp, pend_of_labsU hlab]) hreg
      (fun y e hy he hk => ⟨hok.soft.out y e he hk, Nat.lt_trans (hrankS y e he hk) hy.2⟩) x hx

/-! ## 2. One form for requests apart in their registers -/

/-- A request in the form `F`. -/
def reF (F : Form) (q : Req) : Req := ⟨q.o, q.sur, q.v, F⟩

/-- The form that is, on the registers of each request, the form of the first request that names the register. -/
def glue : List Req → Form
  | [] => whole
  | q :: L => ⟨fun x => if x ∈ flattenNeed q.sur.ned then q.f.isWhole x else (glue L).isWhole x,
      fun x => if x ∈ flattenNeed q.sur.ned then q.f.rest x else (glue L).rest x⟩

/-- Where no register is named twice, the glued form is the form of each request on its registers. -/
theorem glue_agree : ∀ (L : List Req), (regsOf L).Nodup → ∀ q ∈ L, ∀ x ∈ flattenNeed q.sur.ned,
    q.f.isWhole x = (glue L).isWhole x ∧ q.f.rest x = (glue L).rest x
  | [], _, q, hq, _, _ => by cases hq
  | p :: L, hn, q, hq, x, hx => by
    have hn' := nodup_regsOf_append (L1 := [p]) (L2 := L) hn
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [glue, ite_eq_left hx]; exact ⟨trivial, trivial⟩
    · by_cases hp : x ∈ flattenNeed p.sur.ned
      · exact absurd hx (hn'.2.2 p (List.mem_singleton.2 rfl) q hq x hp)
      · have ih := glue_agree L hn'.2.1 q hq x hx
        simp only [glue, ite_eq_right hp]; exact ih

/-- A request in a form that is its own on its registers is honoured the same. -/
theorem fillReq_reF (F : Form) (q : Req) (m : Regs)
    (h : ∀ x ∈ flattenNeed q.sur.ned, q.f.isWhole x = F.isWhole x ∧ q.f.rest x = F.rest x) :
    fillReq m (reF F q) = fillReq m q := by
  unfold fillReq reF
  simp only []
  rw [fillNeed_congr q.f F q.sur.ned q.v m h]

theorem fills_reF (F : Form) (x : Nat) : ∀ (L : List Req),
    (∀ q ∈ L, ∀ y ∈ flattenNeed q.sur.ned, q.f.isWhole y = F.isWhole y ∧ q.f.rest y = F.rest y) → ∀ m,
    fills m ((L.map (reF F)).filter (·.o == x)) = fills m (L.filter (·.o == x))
  | [], _, _ => rfl
  | q :: L, h, m => by
    have ih := fills_reF F x L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    have e : (reF F q).o = q.o := rfl
    rw [e]
    split
    · rw [fills_cons, fills_cons, fillReq_reF F q m (h q (List.mem_cons_self ..))]
      cases fillReq m q with
      | none => rfl
      | some m1 => exact ih m1
    · exact ih m

theorem Reform.map_reF {Φ : Form → Prop} (F : Form) : ∀ {L L' : List Req}, Reform Φ L L' →
    L'.map (reF F) = L.map (reF F)
  | [], [], _ => rfl
  | q :: L, q' :: L', h => by
    rw [List.map_cons, List.map_cons, Reform.map_reF F h.2]
    obtain ⟨⟨h1, h2, h3, _⟩, _⟩ := h
    simp only [reF, h1, h2, h3]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem about_reF (F : Form) (v : Noun) (o : Nat) (l : Lazy LS) :
    (about v o l whole).map (reF F) = about v o l F := by
  simp only [about, entries, List.map_cons, List.map_map]
  rfl

/-- **The requests of a need in forms of their own are the requests in ONE form** (the glued one), where no
register of the need is named twice. -/
theorem reqEq_glue {Φ : Form → Prop} {v : Noun} {o : Nat} {l : Lazy LS} {L' : List Req}
    (hR : Reform Φ (about v o l whole) L') (hn : (lazyRegs l).Nodup) : ReqEq (about v o l (glue L')) L' := by
  intro x m
  rw [← about_reF, ← hR.map_reF (glue L')]
  exact fills_reF (glue L') x L' (glue_agree L' (by rw [hR.regsOf, regsOf_about]; exact hn)) m

theorem jmp0_of_args (j : Jmp) (h : j.args = []) : j = jmp0 j.there := by
  cases j
  simp only at h
  subst h
  rfl

end blurGen

end Formalization.SkaModel.RunSpec
