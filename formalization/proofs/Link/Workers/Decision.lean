import proofs.Link.Workers.Pick
import proofs.Total.RetLerf

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker

structure Memo (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) : Prop where
  plans : Cold.Facts L j c
  reads : ReadCache L j c

structure Keeps (c d : CacheX) : Prop where
  mono : d.mono = c.mono
  nary : d.nary = c.nary
  live : d.rest.live = c.rest.live

theorem Keeps.refl (c) : Keeps c c := ⟨rfl,rfl,rfl⟩
theorem Keeps.trans {c d e} (h : Keeps c d) (k : Keeps d e) : Keeps c e :=
  ⟨k.mono.trans h.mono,k.nary.trans h.nary,k.live.trans h.live⟩

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {who : Bell}
  {v : Lay} {plan baked sur : NeedOrd} {p : Nomm} {offer : Lay} {key : Option Noun}

def Selected (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) (who : Bell)
    (key : Option Noun) (p : Nomm) (offer v : Lay) (sur : NeedOrd) (z : Worker.Entry) : Prop :=
  ∃ d, Memo L j d ∧ Keeps c d ∧ (z.reads v = true → Treap.get d.rest.sure who = some sur) ∧
    ∀ mode q goal region pend b g rin pu a,
      nock (pickFrame mode p q goal region offer (args L j pend) b g (cacheNoun c) rin pu who key a)
        pickBody = some (C (decision z) (state g (cacheNoun d)))

theorem select_plain (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Memo L j c) (hx : ∃ m, realOf L.code who = some m) (hk : plainKey key)
    (hv : layOf p offer = some v) {n : Nomm} (hm : Cold.model L j who = some n)
    (ht : inputPlan n = some plan) (hw : Complete plan) (hb : bakeNeedOrd plan who.less = some baked)
    (hs : Body.Reads L j who sur) :
    ∃ z, choose v plan baked sur who.less = some z ∧ Selected L j c who key p offer v sur z := by
  by_cases flat : ∀ l r, v ≠ Lay.cell l r
  · refine ⟨.whole,?_,c,hc,.refl _,fun h => by contradiction,fun _ _ _ _ _ _ _ _ _ _ =>
      pick_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv flat⟩
    cases v <;> try rfl
    exact False.elim (flat _ _ rfl)
  obtain ⟨l,hr⟩ := Classical.not_forall.mp flat
  obtain ⟨r,he⟩ := Classical.not_forall.mp hr
  obtain rfl := Classical.byContradiction he
  obtain ⟨d,hv',hf,_,hp⟩ := fetch who hin hc.plans hm ht hB
  have hr' : ReadCache L j d := fun x t he => hc.reads x t (hf.sure ▸ he)
  have keep : Keeps c d := ⟨hf.mono,hf.nary,hf.live⟩
  cases hw with
  | leaf =>
    exact ⟨.whole,rfl,d,⟨hv',hr'⟩,keep,fun h => by contradiction,fun _ _ _ _ _ _ _ _ _ _ =>
      pick_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv (hp _ _ _) rfl⟩
  | @pair u w hu hw =>
    cases fit : offerFits (.cell l r) (.pair u w) with
    | true =>
      obtain ⟨hz,hn⟩ := choose_exact (.pair hu.tree hw.tree) hb fit sur
      exact ⟨_,hz,d,⟨hv',hr'⟩,keep,fun h => by rw [hn] at h; contradiction,
        fun _ _ _ _ _ _ _ _ _ _ => pick_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv (hp _ _ _) hb fit⟩
    | false =>
      obtain ⟨e,t,hs',he,hread,hmo,hna,hl,_,hg,hp'⟩ := read_total d hB hcov hin hv' hr' hx
      obtain rfl := hs'.unique hs
      obtain ⟨m,hx⟩ := hx
      obtain ⟨ok,ho⟩ := fitsLocal_some (.cell l r) (.pair u w) t _ (scan_less hB who m hx)
      refine ⟨if ok then .split baked else .whole,?_,e,⟨he,hread⟩,keep.trans ⟨hmo,hna,hl⟩,fun _ => hg,
        fun _ _ _ _ _ _ _ _ _ _ => pick_partial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv (hp _ _ _) hb fit (hp' _ _ _) ho⟩
      rw [choose,ite_eq_right (by simp [fit]),ho]
      rfl

def route (key : Option Noun) (v : Lay) (plan baked sur : NeedOrd) (less : Sock) : Option Worker.Entry :=
  match key with
  | some (.cell _ _) => some .whole
  | _ => choose v plan baked sur less

theorem select_call (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Memo L j c) (hx : ∃ m, realOf L.code who = some m) (ha : Axis10 p)
    (offer : Lay) (key : Option Noun) :
    ∃ v n plan baked sur z, layOf p offer = some v ∧ Cold.model L j who = some n ∧
      inputPlan n = some plan ∧ Complete plan ∧ bakeNeedOrd plan who.less = some baked ∧
      Body.Reads L j who sur ∧ route key v plan baked sur who.less = some z ∧
      Selected L j c who key p offer v sur z := by
  obtain ⟨v,hv⟩ := layOf_some p offer ha
  obtain ⟨n,hm,h10,hcl⟩ := Cold.model_total hB hcov hin hx j
  obtain ⟨plan,ht,hw⟩ := plan_total h10
  obtain ⟨baked,hb,_⟩ := hw.tree.baked who.less
  obtain ⟨sur,hs⟩ : ∃ sur, Body.Reads L j who sur := by
    obtain ⟨m,hx⟩ := hx
    have hless := scan_less hB who m hx
    cases hk : who.less with
    | void => contradiction
    | mk k data =>
      obtain ⟨l,s,u,hl,hu⟩ := Shape.summary hB h10 hcl k
      exact ⟨u,n,k,data,l,s,hm,hk,hcl,hl,hu⟩
  refine ⟨v,n,plan,baked,sur,?_⟩
  have plain := fun k hk => select_plain (key := k) hB hcov hin hc hx hk hv hm ht hw hb hs
  rcases key with _ | (a | ⟨x,y⟩)
  · obtain ⟨z,hz,h⟩ := plain Option.none (.inl rfl)
    exact ⟨z,hv,hm,ht,hw,hb,hs,hz,h⟩
  · obtain ⟨z,hz,h⟩ := plain (some (A a)) (.inr ⟨a,rfl⟩)
    exact ⟨z,hv,hm,ht,hw,hb,hs,hz,h⟩
  · exact ⟨.whole,hv,hm,ht,hw,hb,hs,rfl,c,hc,.refl _,fun h => by contradiction,
      fun _ _ _ _ _ _ _ _ _ _ => pick_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end Formalization.Link.Workers.Run
