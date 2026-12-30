import proofs.Link.Entries.Pick
import proofs.Total.RetLerf

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary

structure Memo (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) : Prop where
  shapes : Cold.Facts L j c
  sure : SureCache L j c

structure Keeps (c d : CacheX) : Prop where
  mono : d.mono = c.mono
  nary : d.nary = c.nary
  live : d.rest.live = c.rest.live

theorem Keeps.refl (c) : Keeps c c := ⟨rfl,rfl,rfl⟩
theorem Keeps.trans {c d e} (h : Keeps c d) (k : Keeps d e) : Keeps c e :=
  ⟨k.mono.trans h.mono,k.nary.trans h.nary,k.live.trans h.live⟩

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {who : Bell}
  {v : Lay} {shape baked sur : NeedOrd} {p : Nomm} {lay : Lay} {key : Option Noun}

def Selected (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) (who : Bell)
    (key : Option Noun) (p : Nomm) (lay v : Lay) (sur : NeedOrd) (z : Nary.Entry) : Prop :=
  ∃ d, Memo L j d ∧ Keeps c d ∧ (z.reads v = true → Treap.get d.rest.sure who = some sur) ∧
    ∀ mode q goal region pend b g rin pu a,
      nock (pickFrame mode p q goal region lay (args L j pend) b g (cacheNoun c) rin pu who key a)
        pickBody = some (C (decision z) (state g (cacheNoun d)))

theorem select_plain (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Memo L j c) (hx : ∃ m, realOf L.code who = some m) (hk : plainKey key)
    (hv : layOf p lay = some v) {n : Nomm} (hm : Cold.model L j who = some n)
    (ht : inputShape who n = some shape) (hw : Complete shape) (hb : bakeNeedOrd shape who.less = some baked)
    (hs : Body.LocalSure L j who sur) :
    ∃ z, choose v shape baked sur who.less = some z ∧ Selected L j c who key p lay v sur z := by
  by_cases flat : ∀ l r, v ≠ Lay.cell l r
  · refine ⟨.mono,?_,c,hc,.refl _,fun h => by contradiction,fun _ _ _ _ _ _ _ _ _ _ =>
      pick_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv flat⟩
    cases v <;> try rfl
    exact False.elim (flat _ _ rfl)
  obtain ⟨l,hr⟩ := Classical.not_forall.mp flat
  obtain ⟨r,he⟩ := Classical.not_forall.mp hr
  obtain rfl := Classical.byContradiction he
  obtain ⟨d,hv',hf,_,hp⟩ := fetch who hin hc.shapes hm ht hB
  have hr' : SureCache L j d := fun x t he => hc.sure x t (hf.sure ▸ he)
  have keep : Keeps c d := ⟨hf.mono,hf.nary,hf.live⟩
  cases hw with
  | leaf =>
    exact ⟨.mono,rfl,d,⟨hv',hr'⟩,keep,fun h => by contradiction,fun _ _ _ _ _ _ _ _ _ _ =>
      pick_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv (hp _ _ _) rfl⟩
  | @pair u w hu hw =>
    cases fit : layFits (.cell l r) (.pair u w) with
    | true =>
      obtain ⟨hz,hn⟩ := choose_exact (.pair hu.tree hw.tree) hb fit sur
      exact ⟨_,hz,d,⟨hv',hr'⟩,keep,fun h => by rw [hn] at h; contradiction,
        fun _ _ _ _ _ _ _ _ _ _ => pick_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv (hp _ _ _) hb fit⟩
    | false =>
      obtain ⟨e,t,hs',he,hread,hmo,hna,hl,_,hg,hp'⟩ := localSure_total d hB hcov hin hv' hr' hx
      obtain rfl := hs'.unique hs
      obtain ⟨m,hx⟩ := hx
      obtain ⟨ok,ho⟩ := layFitsLocal_some (.cell l r) (.pair u w) t _ (scan_less hB who m hx)
      refine ⟨if ok then .nary baked else .mono,?_,e,⟨he,hread⟩,keep.trans ⟨hmo,hna,hl⟩,fun _ => hg,
        fun _ _ _ _ _ _ _ _ _ _ => pick_partial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hv (hp _ _ _) hb fit (hp' _ _ _) ho⟩
      rw [choose,ite_eq_right (by simp [fit]),ho]
      rfl

def route (key : Option Noun) (v : Lay) (shape baked sur : NeedOrd) (less : Sock) : Option Nary.Entry :=
  match key with
  | some (.cell _ _) => some .mono
  | _ => choose v shape baked sur less

theorem select_call (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Memo L j c) (hx : ∃ m, realOf L.code who = some m) (ha : Axis10 p)
    (lay : Lay) (key : Option Noun) :
    ∃ v n shape baked sur z, layOf p lay = some v ∧ Cold.model L j who = some n ∧
      inputShape who n = some shape ∧ Complete shape ∧ bakeNeedOrd shape who.less = some baked ∧
      Body.LocalSure L j who sur ∧ route key v shape baked sur who.less = some z ∧
      Selected L j c who key p lay v sur z := by
  obtain ⟨v,hv⟩ := layOf_some p lay ha
  obtain ⟨n,hm,h10,hcl⟩ := Cold.model_total hB hcov hin hx j
  obtain ⟨shape,ht,hw⟩ := shape_total who h10
  obtain ⟨baked,hb,_⟩ := hw.tree.baked who.less
  obtain ⟨sur,hs⟩ : ∃ sur, Body.LocalSure L j who sur := by
    obtain ⟨m,hx⟩ := hx
    have hless := scan_less hB who m hx
    cases hk : who.less with
    | void => contradiction
    | mk k data =>
      obtain ⟨l,s,u,hl,hu⟩ := Shape.summary hB h10 hcl k
      exact ⟨u,n,k,data,l,s,hm,hk,hcl,hl,hu⟩
  refine ⟨v,n,shape,baked,sur,?_⟩
  have plain := fun k hk => select_plain (key := k) hB hcov hin hc hx hk hv hm ht hw hb hs
  rcases key with _ | (a | ⟨x,y⟩)
  · obtain ⟨z,hz,h⟩ := plain Option.none (.inl rfl)
    exact ⟨z,hv,hm,ht,hw,hb,hs,hz,h⟩
  · obtain ⟨z,hz,h⟩ := plain (some (A a)) (.inr ⟨a,rfl⟩)
    exact ⟨z,hv,hm,ht,hw,hb,hs,hz,h⟩
  · exact ⟨.mono,hv,hm,ht,hw,hb,hs,rfl,c,hc,.refl _,fun h => by contradiction,
      fun _ _ _ _ _ _ _ _ _ _ => pick_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end Formalization.Link.Entries.Run
