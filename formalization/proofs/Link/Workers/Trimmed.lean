import proofs.Link.Workers.Builder
import proofs.Sound.Workers.Guard
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
open SkaModel.Opt
variable {mode : Bool} {l : Masks} {r : Product} {y : Straight TM}
    {bl : TM Blob} {seen : List Nat}

def Trimmed (l : Masks) (r : Product) (m : Bool) (y : Straight TM) : Prop :=
  ∃ bl seen, r.raw.scans l = some (bl,seen) ∧
    if m then y = {r.out with blocks := bl} else Work.Result r.out y bl seen

theorem Trimmed.ready (h : Trimmed l r mode y) (hb : Built L j b mode r) : Prepared y := by
  obtain ⟨bl,seen,hs,hy⟩ := h
  have hp := prepared hb.opt hs
  split at hy
  · exact hy.symm ▸ hp.1
  · obtain ⟨cut,_,rfl,_⟩ := hy
    exact hp.2 cut

theorem Trimmed.unary (h : Trimmed l r true y) (hb : Built L j b true r) :
    y.nargs = 1 ∧ y.need = .this := by
  obtain ⟨bl,seen,hs,hy⟩ := h
  simp only [ite_true] at hy
  subst y
  have hn := hb.cert.sig.1 rfl
  have hc := hb.cert.count
  rw [hn] at hc
  exact ⟨Option.some.inj hc.symm,hn⟩

theorem select_demand {k i : Nat} {vs : List Noun} (h : i + vs.length ≤ k) (seen : List Nat) :
    select (demand k seen) i vs = select (observed seen) i vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have he : demand k seen i = observed seen i := by simp [demand,show i < k by omega]
    simp only [select,he,ih (i := i+1) (by omega)]

def shape (L j b) (m : Bool) := if m then NeedOrd.this else logical L j b

def Matches (l : Masks) (r : Product) (mode : Bool) (d : NeedOrd) (y : Straight TM) :=
  ∀ x ws, (if mode then some [x] else split d x) = some ws →
    ∃ vs, split r.out.need x = some vs ∧ @Agrees libP ⟨⟩ l r.out y vs ws

theorem Trimmed.matchesEntry (stat : StaticCode L) (hL : Valid L) (hb : Has L b)
    (h : Trimmed (network L j).live (build L j b mode) mode y) :
    Matches (network L j).live (build L j b mode) mode (shape L j b mode) y := by
  haveI : LibAt libP := ⟨⟩
  have a := built stat hL hb j mode
  have cnt := a.cert.count
  obtain ⟨bl,seen,hs,hy⟩ := h
  intro x ws he
  cases mode with
  | true =>
    simp only [ite_true] at he hy
    cases he
    subst y
    have hn := a.cert.sig.1 rfl
    rw [hn] at cnt
    exact ⟨[x],by rw [hn];rfl,a.cert.safe.unary (vs := [x]) (Option.some.inj cnt) hs⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hy he
    obtain ⟨cut,hcut,rfl,_⟩ := hy
    obtain ⟨vs,hv,rfl⟩ := (guard_iff _ a.tree).mp he
    have hlen := Option.some.inj ((split_count _ _ _ hv).symm.trans cnt)
    have eq := (network L j).inside b ⟨stat,hL,hb⟩
    change _ = (build L j b false).raw.reads _ at eq
    simp only [Worker.Raw.reads,hs] at eq
    refine ⟨vs,hv,?_⟩
    rw [eq,select_demand (by simp [Product.raw,hlen])]
    exact a.cert.safe.split hlen hs hcut hv

theorem Matches.switch (h : Matches l r mode t y) (ha : Acyclic y.blocks)
    {fuel : Nat} {z : Straight TM} (hs : finishG (passesH fuel).switch y = some z) :
    Matches l r mode t z := by
  haveI : LibAt libP := ⟨⟩
  obtain ⟨bl,he,rfl⟩ := Option.map_eq_some_iff.mp hs
  intro x ws hw
  obtain ⟨vs,hv,ag⟩ := h x ws hw
  exact ⟨vs,hv,ag.switch ha (fuel := fuel) he⟩

theorem Trimmed.finish (stat : StaticCode L) (hL : Valid L) (hb : Has L b)
    (h : Trimmed (network L j).live (build L j b mode) mode y) :
    ∃ fuel z, finishG (passesH fuel).switch y = some z ∧
      (mode = true → z.nargs = 1 ∧ z.need = .this) ∧
      BellContractAt libP (after L j) b mode {z with need := shape L j b mode} := by
  have a := built stat hL hb j mode
  obtain ⟨hn,raw,opt,ks,ho,hs⟩ := h.ready a
  obtain ⟨fuel,z,hz,_,hd,hc⟩ := Trim.finish (x := y) ho hs hn
  have ag := (h.matchesEntry stat hL hb).switch (acyclic_sub ho.acyclic hs.targets) hz
  refine ⟨fuel,z,hz,?_,a.cert.contract stat hL (tables stat hL j) _ ag⟩
  rintro rfl
  rw [hd,hc]
  exact h.unary a

end
end Formalization.Link.Workers.Run
