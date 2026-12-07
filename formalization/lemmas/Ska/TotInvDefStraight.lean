import lemmas.Ska.TotInvGenStraight
import lemmas.Ska.RawInvOutMain
import lemmas.Ska.TotInvUnproxy

/-!
# `+to-straight` keeps `DefUniq`, given the renaming fact (track O41)

`Opt.TotInv` of the straight asks `DefOnceR`, which follows from `DefUniq` of its blocks
(`defOnceR_of_defUniq`).  `+to-straight` (`toStraightF cond blocks ned o`) moves the block at `o` to
`0`, drops bypassable blocks, and renames every register: on the renaming path by `renReg`
(injective), on the map path by the number the map holds at the end for `unproxy cond r` (when there
are proxies) or for `r`.  So a definition of the straight is the image of a definition of `blocks`
at the same site, and `DefUniq` carries over when the renaming is injective on the defined
registers: `renReg` and the map are, and `unproxy cond` is by the renaming fact `UnproxyInj`
(`TotInvUnproxy.lean`; from `KeyDefFree`, no defined register a key of `cond`).

* `DefImg V bl bl'`: every definition of `bl'` is the `V`-image of a definition of `bl` at the same
  site; **`defUniq_of_img`**: `DefUniq bl'` from `DefUniq bl` and `V` injective on `Defd bl`.
* `BR V b b1`: the definitions of a block `b1` are `V`-images of `b`'s, position by position.
* The map path: `rerF_grow` (`+rer` grows the map and holds the number), `GW` (a step grows the map),
  `rewriteOp_dst`, `rewriteBody_dst`, `rewriteBlob_br`, `mapBlocks_img`; the renaming path:
  `renameBlocks_img`; the move of the start: `defUniq_start`.
* **`toStraightF_defUniq`**: `DefUniq` of the straight from `DefUniq blocks` and `UnproxyInj cond blocks`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-! ## Definitions that are images -/

/-- **Every definition of `bl'` is the `V`-image of a definition of `bl` at the same site.** -/
def DefImg (V : Nat → Nat → Prop) (bl bl' : Map Blob) : Prop :=
  ∀ r' s, DefSite bl' r' s → ∃ r, DefSite bl r s ∧ V r r'

/-- **`DefUniq` of an image** under a relation injective on the defined registers. -/
theorem defUniq_of_img {V : Nat → Nat → Prop} {bl bl' : Map Blob} (hU : DefUniq bl) (hI : DefImg V bl bl')
    (hV : ∀ r1 r2 r', Defd bl r1 → Defd bl r2 → V r1 r' → V r2 r' → r1 = r2) : DefUniq bl' := by
  intro r' s s' hs hs'
  obtain ⟨r1, d1, v1⟩ := hI r' s hs
  obtain ⟨r2, d2, v2⟩ := hI r' s' hs'
  have e := hV r1 r2 r' ⟨s, d1⟩ ⟨s', d2⟩ v1 v2
  subst e
  exact hU r1 s s' d1 d2

/-- **The definitions of `b1` are `V`-images of `b`'s**, position by position. -/
def BR (V : Nat → Nat → Prop) (b b1 : Blob) : Prop :=
  (∀ r' ∈ b1.par, ∃ r ∈ b.par, V r r') ∧
    ∀ (i : Nat) op1 d1, b1.body[i]? = some op1 → aliasDst op1 = some d1 →
      ∃ op d, b.body[i]? = some op ∧ aliasDst op = some d ∧ V d d1

theorem BR.mono {V V' : Nat → Nat → Prop} {b b1 : Blob} (h : BR V b b1) (hV : ∀ a b, V a b → V' a b) :
    BR V' b b1 :=
  ⟨fun r' hr => let ⟨r, hr, v⟩ := h.1 r' hr; ⟨r, hr, hV _ _ v⟩,
    fun i op1 d1 h1 h2 => let ⟨op, d, a, b, v⟩ := h.2 i op1 d1 h1 h2; ⟨op, d, a, b, hV _ _ v⟩⟩

/-- **A map of blocks each the `BR`-image of the block at its label** has the image's definitions. -/
theorem defImg_of_br {V : Nat → Nat → Prop} {bl bl' : Map Blob}
    (h : ∀ k b1, HoonMap.get bl' k = some b1 → ∃ b, HoonMap.get bl k = some b ∧ BR V b b1) :
    DefImg V bl bl' := by
  rintro r' ⟨k, _ | i⟩ hs
  · obtain ⟨b1, hb1, hr⟩ := hs
    obtain ⟨b, hb, br⟩ := h k b1 hb1
    obtain ⟨r, hr, v⟩ := br.1 r' hr
    exact ⟨r, ⟨b, hb, hr⟩, v⟩
  · obtain ⟨b1, op1, hb1, ho, hd⟩ := hs
    obtain ⟨b, hb, br⟩ := h k b1 hb1
    obtain ⟨op, d, ho', hd', v⟩ := br.2 i op1 r' ho hd
    exact ⟨d, ⟨b, op, hb, ho', hd'⟩, v⟩

/-! ## The map path -/

/-- The map grows. -/
def MGrow (st st' : Nat × Map Nat) : Prop := ∀ a v, HoonMap.get st.2 a = some v → HoonMap.get st'.2 a = some v

theorem MGrow.trans {s0 s1 s2 : Nat × Map Nat} (a : MGrow s0 s1) (b : MGrow s1 s2) : MGrow s0 s2 :=
  fun x v h => b x v (a x v h)

/-- A step of the map path grows the map. -/
def GW {α : Type} (m : RM Map α) : Prop := ∀ st x st', m st = some (x, st') → MGrow st st'

theorem gw_pure {α : Type} (a : α) : GW (pure a : RM Map α) := fun st x st' e => by
  rw [pureR_apply] at e; cases e; exact fun _ _ h => h

theorem gw_bind {α β : Type} {m : RM Map α} {f : α → RM Map β} (hm : GW m) (hf : ∀ a, GW (f a)) :
    GW (m >>= f) := fun st x st' e => by
  rw [bindR_apply] at e
  obtain ⟨⟨a, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  exact (hm st a s1 e1).trans (hf a s1 x st' e2)

theorem gw_liftR {α : Type} (x : Option α) : GW (liftR x : RM Map α) := fun st y st' e => by
  unfold liftR at e
  obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact fun _ _ h => h

theorem gw_mapM {α β : Type} {f : α → RM Map β} (hf : ∀ a, GW (f a)) : ∀ l : List α, GW (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact gw_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact gw_bind (hf a) fun _ => gw_bind (gw_mapM hf l) fun _ => gw_pure _

/-- **`+rer` without `run`** grows the map and holds the number it gives (`rerF_spec` without
`RenInj`). -/
theorem rerF_grow {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat} {r : Nat}
    {st : Nat × Map Nat} {x : Nat} {st' : Nat × Map Nat} (h : rer cond proxies false ren r st = some (x, st')) :
    MGrow st st' ∧ HoonMap.get st'.2 (if proxies then unproxy cond r else r) = some x := by
  unfold rer at h
  simp only [Bool.false_eq_true, if_false] at h
  generalize (if proxies then unproxy cond r else r) = u at h ⊢
  split at h
  · rename_i r1 hr1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ h => h, hr1⟩
  · rename_i hr1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun a v ha => ?_, by simp [HoonMap.get_put]⟩
    have : a ≠ u := fun e => by subst e; rw [hr1] at ha; cases ha
    simp only [HoonMap.get_put, if_neg this]; exact ha

section MapPath
variable {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat}

theorem gw_rer (r : Nat) : GW (rer cond proxies false ren r : RM Map Nat) := fun _ _ _ e => (rerF_grow e).1

theorem gw_rewriteOp (p : Pole) : GW (rewriteOp (rer cond proxies false ren) p) := by
  cases p <;> simp only [rewriteOp, rewritePar] <;>
    repeat (first | exact gw_pure _ | exact gw_rer _ | exact gw_mapM gw_rer _ |
      refine gw_bind (gw_rer _) fun _ => ?_ | refine gw_bind (gw_mapM gw_rer _) fun _ => ?_)

theorem gw_rewriteArgs (j : Jmp) : GW (rewriteArgs (rer cond proxies false ren) j) := by
  unfold rewriteArgs
  split
  · exact gw_pure _
  · refine gw_bind (gw_mapM (fun a => ?_) _) fun _ => gw_pure _
    cases a
    · exact gw_pure _
    · exact gw_bind (gw_rer _) fun _ => gw_pure _

theorem gw_rewriteFin (bs : Map Blob) (t : Termin) : GW (rewriteFin (rer cond proxies false ren) bs t) := by
  have hj : ∀ br (j : Jmp), GW ((liftR (chase bs br j) : RM Map Jmp) >>= fun j =>
      rewriteArgs (rer cond proxies false ren) j) :=
    fun br j => gw_bind (gw_liftR _) fun _ => gw_rewriteArgs _
  cases t
  case bom y =>
    cases y <;> simp only [rewriteFin]
    · exact gw_pure _
    · exact gw_bind (gw_liftR _) fun _ => gw_pure _
  all_goals simp only [rewriteFin, Comp.rewriteJump, Comp.rewriteHop, rewritePar] <;>
    repeat (first | exact gw_pure _ | exact gw_rer _ |
      refine gw_bind (gw_rer _) fun _ => ?_ | refine gw_bind (gw_mapM gw_rer _) fun _ => ?_ |
      refine gw_bind (hj _ _) fun _ => ?_ | refine gw_bind (gw_liftR _) fun _ => ?_)
  all_goals exact fun st x st' e => by simp at e

/-- **The destination of a renamed op** is the number the map holds at the end for the op's
(unproxied) destination: the destination is renamed last. -/
theorem rewriteOp_dst (p : Pole) {st : Nat × Map Nat} {x : Pole} {st' : Nat × Map Nat}
    (e : rewriteOp (rer cond proxies false ren) p st = some (x, st')) :
    ∀ d1, aliasDst x = some d1 → ∃ d, aliasDst p = some d ∧
      HoonMap.get st'.2 (if proxies then unproxy cond d else d) = some d1 := by
  intro d1 hd
  cases p <;> simp only [rewriteOp, rewritePar, bindR_apply, pureR_apply] at e <;>
    (repeat (obtain ⟨⟨_, _⟩, _, e⟩ := Option.bind_eq_some_iff.mp e)) <;>
    simp only [Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
    simp only [aliasDst, Option.some.injEq, reduceCtorEq] at hd <;> subst hd <;>
    exact ⟨_, rfl, (rerF_grow ‹rer cond proxies false ren _ _ = some _›).2⟩

/-- **The destinations of a renamed body**, position by position, at the end of the body. -/
theorem rewriteBody_dst : ∀ (l : List Pole) {st : Nat × Map Nat} {l1 : List Pole} {st' : Nat × Map Nat},
    rewriteBody (rer cond proxies false ren) l st = some (l1, st') →
    ∀ (i : Nat) op1 d1, l1[i]? = some op1 → aliasDst op1 = some d1 → ∃ op d, l[i]? = some op ∧ aliasDst op = some d ∧
      HoonMap.get st'.2 (if proxies then unproxy cond d else d) = some d1
  | [], st, l1, st', e => by
    simp only [rewriteBody, List.mapM_nil, pureR_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    intro i op1 d1 h; simp at h
  | p :: l, st, l1, st', e => by
    simp only [rewriteBody, List.mapM_cons, bindR_apply, pureR_apply, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, s1⟩, e1, ⟨xs, s2⟩, e2, e⟩ := e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    intro i op1 d1 h hd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      obtain ⟨d, hd', v⟩ := rewriteOp_dst p e1 d1 hd
      exact ⟨p, d, rfl, hd', gw_mapM (fun q => gw_rewriteOp q) l s1 xs s2 e2 _ _ v⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨op, d, ho, hd', v⟩ := rewriteBody_dst l e2 i op1 d1 h hd
      exact ⟨op, d, by simpa using ho, hd', v⟩

/-- `F2` gives the images of the second list's members. -/
theorem f2_mem {R : Nat → Nat → Prop} : ∀ {l l' : List Nat}, F2 R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, F2.nil, b, hb => absurd hb List.not_mem_nil
  | _, _, F2.cons h t, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, r⟩ := f2_mem t b hb; exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

/-- **A block of the map path without `run`**: its definitions are images under the map at the end,
and the map grows and stays injective. -/
theorem rewriteBlob_br (bs : Map Blob) {b : Blob} {st : Nat × Map Nat} {b1 : Blob} {st' : Nat × Map Nat}
    (h : RenInj st) (e : rewriteBlob (rer cond proxies false ren) bs b st = some (b1, st')) :
    BR (fun r r' => HoonMap.get st'.2 (if proxies then unproxy cond r else r) = some r') b b1 ∧
      MGrow st st' ∧ RenInj st' := by
  have e' : ((rewritePar (rer cond proxies false ren) b.par st).bind fun x =>
      (rewriteBody (rer cond proxies false ren) b.body x.2).bind fun y =>
        (rewriteFin (rer cond proxies false ren) bs b.fin y.2).bind fun z =>
          some ((⟨x.1, y.1, z.1⟩ : Blob), z.2)) = some (b1, st') := e
  obtain ⟨⟨par1, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e'
  obtain ⟨⟨body1, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨fin1, s3⟩, e3, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨h1, g1, f1⟩ := rewriteParF_spec b.par st par1 s1 h e1
  have g2 : MGrow s1 s2 := gw_mapM (fun q => gw_rewriteOp q) b.body s1 body1 s2 e2
  have g3 : MGrow s2 s3 := gw_rewriteFin bs b.fin s2 fin1 s3 e3
  have hr : ∀ a, RK (rer cond proxies false ren a : RM Map Nat) := rk_rer cond proxies false ren
  refine ⟨⟨fun r' hr' => ?_, fun i op1 d1 ho hd => ?_⟩, fun a v ha => g3 a v (g2 a v (g1 a v ha)),
    rk_rewriteFin hr bs b.fin s2 _ _ (rk_rewriteBody hr b.body s1 _ _ h1 e2) e3⟩
  · obtain ⟨r, hr, v⟩ := f2_mem f1 r' hr'
    exact ⟨r, hr, g3 _ _ (g2 _ _ v)⟩
  · obtain ⟨op, d, ho', hd', v⟩ := rewriteBody_dst b.body e2 i op1 d1 ho hd
    exact ⟨op, d, ho', hd', g3 _ _ v⟩

variable [HoonMapKeys Map]

/-- **The map path without `run`**: every kept block is the image of the block at its label under
the map at the end, which is injective. -/
theorem mapBlocks_img {bs : Map Blob} {st0 : Nat × Map Nat} (h0 : RenInj st0) {new : Map Blob}
    (h : mapBlocks (rer cond proxies false ren) bs st0 = some new) :
    ∃ st : Nat × Map Nat, RenInj st ∧ ∀ k b1, HoonMap.get new k = some b1 → ∃ b, HoonMap.get bs k = some b ∧
      BR (fun r r' => HoonMap.get st.2 (if proxies then unproxy cond r else r) = some r') b b1 := by
  unfold mapBlocks at h
  obtain ⟨⟨new', st'⟩, h2, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  refine ⟨st', foldlBind_inv (I := fun p : Map Blob × (Nat × Map Nat) => RenInj p.2 ∧
      ∀ k b1, HoonMap.get p.1 k = some b1 → ∃ b, HoonMap.get bs k = some b ∧
        BR (fun r r' => HoonMap.get p.2.2 (if proxies then unproxy cond r else r) = some r') b b1)
    (fun k p p' hp hs => ?_) (HoonMapKeys.keys bs) (some (HoonMap.empty, st0))
    (fun b hb => by
      cases hb
      exact ⟨h0, fun k b1 hb1 => by rw [HoonMap.get_empty] at hb1; cases hb1⟩)
    (new', st') h2⟩
  obtain ⟨m, st⟩ := p
  dsimp only at hs
  revert hs
  refine bind_all (Q := fun p' : Map Blob × (Nat × Map Nat) => RenInj p'.2 ∧
      ∀ k b1, HoonMap.get p'.1 k = some b1 → ∃ b, HoonMap.get bs k = some b ∧
        BR (fun r r' => HoonMap.get p'.2.2 (if proxies then unproxy cond r else r) = some r') b b1)
    (fun b hb p' => ?_) p'
  split
  · intro hk; cases hk; exact hp
  · intro hk
    cases e : rewriteBlob (rer cond proxies false ren) bs b st with
    | none => rw [e] at hk; cases hk
    | some x =>
      rw [e] at hk; cases hk
      obtain ⟨b1, s1⟩ := x
      obtain ⟨br, g, hs⟩ := rewriteBlob_br bs hp.1 e
      refine ⟨hs, fun k' b1' hb1' => ?_⟩
      simp only [HoonMap.get_put] at hb1'
      split at hb1'
      · cases hb1'; rename_i hk'; subst hk'; exact ⟨b, hb, br⟩
      · obtain ⟨b0, hb0, br0⟩ := hp.2 k' b1' hb1'
        exact ⟨b0, hb0, br0.mono fun _ _ v => g _ _ v⟩

end MapPath

variable [HoonMapKeys Map]

/-- **The renaming path**: every kept block is the image of the block at its label under `ren`. -/
theorem renameBlocks_img {bs : Map Blob} {ren : Nat → Nat} {new : Map Blob} (h : renameBlocks bs ren = some new) :
    ∀ k b1, HoonMap.get new k = some b1 → ∃ b, HoonMap.get bs k = some b ∧ BR (fun r r' => ren r = r') b b1 := by
  intro k b1 hk
  obtain ⟨b, hb, kb⟩ := renameBlocks_get h hk
  refine ⟨b, hb, ?_⟩
  unfold keepBlock at kb
  split at kb
  · cases kb
  obtain ⟨fin, -, e⟩ := Option.map_eq_some_iff.mp kb
  cases e
  refine ⟨fun r' hr => ?_, fun i op1 d1 ho hd => ?_⟩
  · obtain ⟨r, hr0, rfl⟩ := List.mem_map.mp hr
    exact ⟨r, hr0, rfl⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at ho
    obtain ⟨op, ho, rfl⟩ := ho
    rw [dst_ren, Option.map_eq_some_iff] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    exact ⟨op, d, ho, hd, rfl⟩

/-- **The move of the start block to `0`** keeps `DefUniq` and the definitions. -/
theorem defUniq_start {blocks : Map Blob} {o : Nat} {start : Blob} (hst : HoonMap.get blocks o = some start)
    (hU : DefUniq blocks) :
    DefUniq (HoonMap.put (HoonMap.del blocks o) 0 start) ∧
      ∀ r, Defd (HoonMap.put (HoonMap.del blocks o) 0 start) r → Defd blocks r := by
  have get : ∀ k b, HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k = some b →
      HoonMap.get blocks (if k = 0 then o else k) = some b ∧ (k ≠ 0 → k ≠ o) := by
    intro k b hb
    simp only [HoonMap.get_put, HoonMap.get_del] at hb
    split at hb
    · cases hb; rename_i h0; simp only [if_pos h0]; exact ⟨hst, fun h => absurd h0 h⟩
    · rename_i h0
      split at hb
      · cases hb
      · rename_i hko; simp only [if_neg h0]; exact ⟨hb, fun _ e => hko e⟩
  have site : ∀ r k x, DefSite (HoonMap.put (HoonMap.del blocks o) 0 start) r (k, x) →
      DefSite blocks r (if k = 0 then o else k, x) ∧ (k ≠ 0 → k ≠ o) := by
    rintro r k (_ | i) hs
    · obtain ⟨b, hb, hr⟩ := hs
      exact ⟨⟨b, (get k b hb).1, hr⟩, (get k b hb).2⟩
    · obtain ⟨b, op, hb, ho, hd⟩ := hs
      exact ⟨⟨b, op, (get k b hb).1, ho, hd⟩, (get k b hb).2⟩
  refine ⟨fun r s s' hs hs' => ?_, fun r ⟨s, hs⟩ => ⟨_, (site r s.1 s.2 hs).1⟩⟩
  obtain ⟨k, x⟩ := s
  obtain ⟨k', x'⟩ := s'
  obtain ⟨d, n⟩ := site r k x hs
  obtain ⟨d', n'⟩ := site r k' x' hs'
  have e := hU r _ _ d d'
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  congr 1
  by_cases h0 : k = 0 <;> by_cases h0' : k' = 0 <;> simp only [h0, h0', if_true, if_false] at e1
  · rw [h0, h0']
  · exact absurd e1.symm (n' h0')
  · exact absurd e1 (n h0)
  · exact e1

/-- **`+to-straight` keeps `DefUniq`**, on both of its paths, from the renaming fact of the blocks
(`UnproxyInj`: `unproxy cond` injective on the defined registers). -/
theorem toStraightF_defUniq {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need} {o : Nat}
    {c : Straight Map} (hU : DefUniq blocks) (hI : UnproxyInj cond blocks)
    (h : toStraightF cond blocks ned o = some c) : DefUniq c.blocks := by
  unfold toStraightF at h
  simp only at h
  cases hst : HoonMap.get blocks o with
  | none => rw [hst] at h; cases h
  | some start =>
  rw [hst, Option.bind_some] at h
  obtain ⟨hUb, hDb⟩ := defUniq_start hst hU
  generalize HoonMap.put (HoonMap.del blocks o) 0 start = bs at h hUb hDb
  have hu : ∀ (proxies : Bool) r1 r2, Defd bs r1 → Defd bs r2 →
      (if proxies then unproxy cond r1 else r1) = (if proxies then unproxy cond r2 else r2) → r1 = r2 := by
    intro proxies r1 r2 d1 d2 e
    cases proxies
    · exact e
    · exact hI r1 r2 (hDb r1 d1) (hDb r2 d2) e
  revert h
  refine bind_all (Q := fun c : Straight Map => DefUniq c.blocks) (fun x hx c => ?_) c
  obtain ⟨input, st⟩ := x
  dsimp only
  have hin : RenInj st := by
    unfold rewriteInput at hx
    simp only [if_true] at hx
    exact rk_rewriteInputGo (rk_rer _ _ _ _) _ _ _ _
      ⟨(fun a b v ha => by rw [HoonMap.get_empty] at ha; cases ha),
        (fun a v ha => by rw [HoonMap.get_empty] at ha; cases ha)⟩ hx
  split
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    exact defUniq_of_img hUb (defImg_of_br (renameBlocks_img h2))
      fun r1 r2 r' _ _ v1 v2 => renReg_inj _ _ r1 r2 (v1.trans v2.symm)
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    generalize isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0 = run at h2
    cases run
    · obtain ⟨stf, hf, hb⟩ := mapBlocks_img hin h2
      exact defUniq_of_img hUb (defImg_of_br hb)
        fun r1 r2 r' d1 d2 v1 v2 => hu _ r1 r2 d1 d2 (hf.1 _ _ r' v1 v2)
    · rw [mapBlocks_stateless (fun a st => rerT_apply cond _ (renReg _ _) a st)] at h2
      exact defUniq_of_img hUb (defImg_of_br (renameBlocks_img h2))
        fun r1 r2 r' d1 d2 v1 v2 => hu _ r1 r2 d1 d2 (renReg_inj _ _ _ _ (v1.trans v2.symm))

#check @DefImg
#check @defUniq_of_img
#check @BR
#check @defImg_of_br
#check @MGrow
#check @GW
#check @rerF_grow
#check @rewriteOp_dst
#check @rewriteBody_dst
#check @f2_mem
#check @rewriteBlob_br
#check @mapBlocks_img
#check @renameBlocks_img
#check @defUniq_start
#check @toStraightF_defUniq
#print axioms toStraightF_defUniq

end Raw
end SkaModel
end Formalization
