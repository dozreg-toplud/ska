import proofs.Link.Workers.Mean

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {mode : Bool} {k : Nat} {offer : Lay}
    {p q : Nomm} {who : Bell} {key : Option Noun} {a : Sock}

theorem direct_link (hL : Valid L) (hx : ∃ m, realOf L.code who = some m)
    (ha : Axis10 p) (cp : Closed L p) (cq : Closed L q)
    (hs : Static L (.n2 p q (some (who,key,a))))
    (hp : Linked L j mode k offer p) (hq : Linked L j mode k offer q) :
    Linked L j mode (k+1) offer (.n2 p q (some (who,key,a))) := by
  intro goal region
  cases hu : unused ((env L j).pure who) goal with
  | false => exact call_live hL hx ha cp.hint cq.hint hp hq hu key a region
  | true =>
    simp only [run,step,hu,ite_true]
    cases goal with
    | next laz th =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hu
      exact case_call_pure hL p q who key a laz th hs rfl h1 h2 hp hq
    | _ => contradiction

theorem linked (hL : Valid L) (j : JX FinMap Total.Regs) (mode : Bool)
    (n : Nomm) (ha : Axis10 n) (hc : Closed L n) (k : Nat) (hk : Total.nsz n ≤ k) (v : Lay) :
    Linked L j mode k v n := by
  induction k generalizing n v with
  | zero => cases n <;> simp [Total.nsz] at hk
  | succ k ih =>
    have hs := hc.static hL ha
    cases n <;> simp only [Total.nsz] at hk
    case n2 p q info =>
      rcases info with _ | ⟨b,key,a⟩
      · exact fun _ _ => case_call_indirect hL p q hs (ih p ha.1 (hc.left rfl) (by omega) v)
          (ih q ha.2 (hc.right rfl) (by omega) v)
      · obtain ⟨hx,cp,cq⟩ := hc.direct (who := b) (p := p) (q := q) rfl
        exact direct_link hL hx ha.1 cp cq hs (ih p ha.1 cp (by omega) v) (ih q ha.2 cq (by omega) v)
    case mean p b q body key =>
      obtain ⟨_,cp,cq⟩ := hc.direct (who := b) (p := p) (q := q) rfl
      have ch : Closed L (.n11d Tag.mean p q body) := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      exact mean_link hL p b q body key hs (ch.static hL ha)
        (ih p ha.1 cp (by omega) v) (ih q ha.2 cq (by omega) v)
    case n7 p q =>
      exact compose_link ha.1 (ih p ha.1 (hc.left rfl) (by omega) v) (ih q ha.2 (hc.right rfl) (by omega))
    case n0 ax => exact fun _ _ => case_n0 (fuel := k) hL ax hs
    case n1 x => exact fun _ _ => case_n1 (fuel := k) hL x hs
    case n3 p => exact fun _ _ => case_n3 hL p hs (ih p ha hc (by omega) v)
    case n4 p => exact fun _ _ => case_n4 hL p hs (ih p ha hc (by omega) v)
    case cons p q =>
      exact fun _ _ => case_cons hL p q hs (ih p ha.1 (hc.left rfl) (by omega) v)
        (ih q ha.2 (hc.right rfl) (by omega) v)
    case n5 p q =>
      exact fun _ _ => case_n5 hL p q hs (ih p ha.1 (hc.left rfl) (by omega) v)
        (ih q ha.2 (hc.right rfl) (by omega) v)
    case n6 p q r =>
      obtain ⟨cp,cq,cr⟩ := hc.three
      exact fun _ _ => case_n6 hL p q r hs (ih p ha.1 cp (by omega) v)
        (ih q ha.2.1 cq (by omega) v) (ih r ha.2.2 cr (by omega) v)
    case n10 a p q =>
      exact fun _ _ => case_n10 hL a p q hs (ih p ha.2.1 (hc.left rfl) (by omega) v)
        (ih q ha.2.2 (hc.right rfl) (by omega) v)
    case n11s tag q body =>
      exact fun _ _ => case_hint_static hL tag q body hs (ih q ha hc (by omega) v)
    case n11d tag p q body =>
      exact fun _ _ => case_hint_dynamic hL tag p q body hs (ih p ha.1 (hc.left rfl) (by omega) v)
        (ih q ha.2 (hc.right rfl) (by omega) v)
    case n12 p q =>
      exact fun _ _ => case_n12 hL p q hs (ih p ha.1 (hc.left rfl) (by omega) v)
        (ih q ha.2 (hc.right rfl) (by omega) v)

end
end Formalization.Link.Workers.Run
