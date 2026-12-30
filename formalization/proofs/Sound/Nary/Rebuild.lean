import proofs.Sound.Nary.InputShape
import proofs.Sound.Compile.FinSoft
import proofs.Sound.Compile.FinPre
import proofs.Sound.Compile.FinShapeLerf

/-!
# Reconstructing a whole argument without a parent register

The input to coerce-lazy is the allocated shape before baking. It has
every leaf, including those later supplied by immediate loads. After
baking, omitted leaves would invalidate the equality below.
-/
namespace Formalization.SkaModel.Nary
open Nock Comp RunSpec Raw.RawStGenCheck

theorem Complete.exact {n} (h : Complete n) {k : Sock} {x y : Noun}
    (hr : Reb n k x y) : y = x := by
  induction h generalizing k x y with
  | leaf => exact hr
  | pair _ _ ih jh =>
    cases x with
    | atom => exact hr
    | cell a b =>
      rcases hr with e | ⟨c,d,rfl,hc,hd⟩
      · exact e
      · rw [ih hc,jh hd]

theorem rebuild_total {nd : Need} (h : Complete (needToOrd nd)) (ax : Nat) (k : Sock) (g : Comp.Gen TM) :
    ∃ ops r g', softConsM [] nd ax k g = some (([],ops,r),g') := by
  induction nd generalizing ax k g with
  | none | both | lax => cases h
  | this r => exact ⟨[],r,g,by simp [softConsM]; rfl⟩
  | pair a b ih jh =>
    cases h with
    | pair ha hb =>
      obtain ⟨l,i,g₁,hl⟩ := ih ha (Hoon.pegF ax 2) (So.hed k) g
      obtain ⟨r,j,g₂,hr⟩ := jh hb (Hoon.pegF ax 3) (So.tel k) g₁
      refine ⟨l ++ r ++ [.con i j g₂.re],g₂.re,{g₂ with re := g₂.re+1},?_⟩
      rw [softConsM.eq_def]
      simp only [List.lookup_nil,bind,StateT.bind,hl,hr,Option.bind_some]
      rfl

variable {libS : Lib} [LibAt libS] in
theorem rebuild {nd : Need} {g : Comp.Gen TM} (h : Complete (needToOrd nd))
    (bounds : ∀ i ∈ flattenNeed nd, i < g.re) :
    ∃ ops r g', softConsM [] nd 1 Sock.dunno g = some (([],ops,r),g') ∧
      r < g'.re ∧ g.re ≤ g'.re ∧
      ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (v : Noun) (M : Regs),
        Holds nd v M → ∃ M', runOps O scry st M tr ops = some (Tone.zero (A 0),M',tr,st) ∧
          (∀ i, i < g.re → HoonMap.get M' i = HoonMap.get M i) ∧ read r M' = some v := by
  obtain ⟨ops,r,g',he⟩ := rebuild_total h 1 Sock.dunno g
  obtain ⟨_,le,lt,_,_,hs⟩ := softCons_sem _ _ _ _ _ _ _ _ he bounds
  refine ⟨ops,r,g',he,lt,le,?_⟩
  intro σ O scry st tr v M hv
  obtain ⟨M',x,hr,hf,hx,heq⟩ := hs O scry st tr v M hv
  exact ⟨M',hr,hf,(h.exact heq) ▸ hx⟩

theorem shape_allocated {who : Bell} {n : Nomm} (ha : Total.Axis10 n) {t : NeedOrd} (ht : inputShape who n = some t)
    {g g' : Comp.Gen TM} {nd : Need} (he : needOrdAllocRegs t g = some (nd,g')) :
    Complete (needToOrd nd) ∧ ∀ i ∈ flattenNeed nd, i < g'.re := by
  obtain ⟨_,ht',h⟩ := shape_total who ha
  rw [ht] at ht'
  cases ht'
  rw [(Drv.allocRegs_ord t he).1]
  exact ⟨h,fun i hi => ((allocRegs_fresh t g g' nd he).2.2 i hi).2⟩

end Formalization.SkaModel.Nary
