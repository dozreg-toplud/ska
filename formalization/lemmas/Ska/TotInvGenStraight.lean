import lemmas.Ska.StInvStraight
import lemmas.Ska.NoLtiStraight

/-!
# `+to-straight` keeps `ParNodup`, given the proxy fact (track O19)

`Opt.TotInv` of the straight asks `ParNodup` (every block's parameters distinct).  `+to-straight`
(`toStraightF`) renames every parameter `r` of a kept block: on the renaming path by `renReg`
(injective), on the map path by the number its `+rer` gives to `unproxy cond r` (when there are
proxies) or to `r`, numbering a register at its first meeting.  `unproxy` is not injective, so the
premise is the proxy fact `ParNodupU cond blocks`: no block has two parameters that unproxy to one
register.  Executed at the 483 registered compiles on the state handed to `finPes`
(`checks/Ska/TotInvGenCheck.lean`, track O19).

* `RenInj st`: the map of the map path is injective and below its counter; `RK m`: a step keeps it;
  `rk_rer`, and every rewrite of the map path (`rk_rewriteBlob`, `rk_rewriteInput`);
* `rerF_spec`: the number `+rer` gives (without `run`) is the map's at the end;
  `rewritePar_nodup`: the renamed parameters of a block are distinct;
* **`toStraightF_parNodup`**: `ParNodupU cond blocks` gives `ParNodup` of the straight, on both
  paths; `parNodupU_of`: no parameter a key of `cond`, and `ParNodup`, give `ParNodupU`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- **The proxy fact**: no block has two parameters that unproxy to one register. -/
def ParNodupU (cond : Map (Nat × List Nat)) (bl : Map Blob) : Prop :=
  ∀ o b, HoonMap.get bl o = some b → (b.par.map (unproxy cond)).Nodup

/-- No parameter a key of `cond`, and distinct parameters, give the proxy fact. -/
theorem parNodupU_of {cond : Map (Nat × List Nat)} {bl : Map Blob} (hP : Opt.ParNodup bl)
    (hK : ∀ o b, HoonMap.get bl o = some b → ∀ r ∈ b.par, HoonMap.get cond r = Option.none) :
    ParNodupU cond bl := by
  intro o b hb
  have e : b.par.map (unproxy cond) = b.par := by
    conv => rhs; rw [← List.map_id b.par]
    refine List.map_congr_left fun r hr => ?_
    simp only [unproxy, hK o b hb r hr, id]
  rw [e]; exact hP o b hb

/-! ## The state of the map path -/

/-- **The numbering is injective and below the counter.** -/
def RenInj (st : Nat × Map Nat) : Prop :=
  (∀ a b v, HoonMap.get st.2 a = some v → HoonMap.get st.2 b = some v → a = b) ∧
    ∀ a v, HoonMap.get st.2 a = some v → v < st.1

/-- A step of the map path keeps `RenInj`. -/
def RK {α : Type} (m : RM Map α) : Prop := ∀ st x st', RenInj st → m st = some (x, st') → RenInj st'

theorem rk_pure {α : Type} (a : α) : RK (pure a : RM Map α) := fun st x st' h e => by
  rw [pureR_apply] at e; cases e; exact h

theorem rk_bind {α β : Type} {m : RM Map α} {f : α → RM Map β} (hm : RK m) (hf : ∀ a, RK (f a)) :
    RK (m >>= f) := fun st x st' h e => by
  rw [bindR_apply] at e
  obtain ⟨⟨a, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  exact hf a s1 x st' (hm st a s1 h e1) e2

theorem rk_liftR {α : Type} (x : Option α) : RK (liftR x : RM Map α) := fun st y st' h e => by
  unfold liftR at e
  obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact h

theorem rk_mapM {α β : Type} {f : α → RM Map β} (hf : ∀ a, RK (f a)) : ∀ l : List α, RK (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact rk_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact rk_bind (hf a) fun _ => rk_bind (rk_mapM hf l) fun _ => rk_pure _

/-- **`+rer` without `run`**: the map grows, keeps `RenInj`, and holds the number at the end. -/
theorem rerF_spec {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat} {r : Nat}
    {st : Nat × Map Nat} {x : Nat} {st' : Nat × Map Nat} (h : rer cond proxies false ren r st = some (x, st'))
    (hm : RenInj st) :
    RenInj st' ∧ (∀ a v, HoonMap.get st.2 a = some v → HoonMap.get st'.2 a = some v) ∧
      HoonMap.get st'.2 (if proxies then unproxy cond r else r) = some x := by
  unfold rer at h
  simp only [Bool.false_eq_true, if_false] at h
  generalize (if proxies then unproxy cond r else r) = u at h ⊢
  split at h
  · rename_i r1 hr1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, fun _ _ h => h, hr1⟩
  · rename_i hr1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have old : ∀ a v, HoonMap.get st.2 a = some v → a ≠ u := fun a v ha e => by
      subst e; rw [hr1] at ha; cases ha
    refine ⟨⟨fun a b v ha hb => ?_, fun a v ha => ?_⟩, fun a v ha => ?_, by simp [HoonMap.get_put]⟩
    · simp only [HoonMap.get_put] at ha hb
      split at ha <;> split at hb
      · rename_i e1 e2; rw [e1, e2]
      · cases ha; have := hm.2 _ _ hb; omega
      · cases hb; have := hm.2 _ _ ha; omega
      · exact hm.1 a b v ha hb
    · simp only [HoonMap.get_put] at ha
      split at ha
      · cases ha; omega
      · have := hm.2 _ _ ha; omega
    · simp only [HoonMap.get_put, if_neg (old a v ha)]; exact ha

/-- `+rer` with `run` is stateless. -/
theorem rerT_apply (cond : Map (Nat × List Nat)) (proxies : Bool) (ren : Nat → Nat) (r : Nat) (st : Nat × Map Nat) :
    rer cond proxies true ren r st = some (ren (if proxies then unproxy cond r else r), st) := rfl

theorem rk_rer (cond : Map (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (r : Nat) :
    RK (rer cond proxies run ren r : RM Map Nat) := fun st x st' h e => by
  cases run
  · exact (rerF_spec e h).1
  · rw [rerT_apply] at e; cases e; exact h

section Rewrite
variable {rr : Nat → RM Map Nat} (hr : ∀ a, RK (rr a))
include hr

theorem rk_rewriteOp (p : Pole) : RK (rewriteOp rr p) := by
  cases p <;> simp only [rewriteOp, rewritePar] <;>
    repeat (first | exact rk_pure _ | exact hr _ | exact rk_mapM hr _ |
      refine rk_bind (hr _) fun _ => ?_ | refine rk_bind (rk_mapM hr _) fun _ => ?_)

theorem rk_rewriteBody (l : List Pole) : RK (rewriteBody rr l) := rk_mapM (rk_rewriteOp hr) l

theorem rk_rewriteArgs (j : Jmp) : RK (rewriteArgs rr j) := by
  unfold rewriteArgs
  split
  · exact rk_pure _
  · refine rk_bind (rk_mapM (fun a => ?_) _) fun _ => rk_pure _
    cases a
    · exact rk_pure _
    · exact rk_bind (hr _) fun _ => rk_pure _

theorem rk_rewriteFin (bs : Map Blob) (t : Termin) : RK (rewriteFin rr bs t) := by
  have hj : ∀ br (j : Jmp), RK ((liftR (chase bs br j) : RM Map Jmp) >>= fun j => rewriteArgs rr j) :=
    fun br j => rk_bind (rk_liftR _) fun _ => rk_rewriteArgs hr _
  cases t
  case bom y =>
    cases y <;> simp only [rewriteFin]
    · exact rk_pure _
    · exact rk_bind (rk_liftR _) fun _ => rk_pure _
  all_goals simp only [rewriteFin, rewriteJump, rewriteHop, rewritePar] <;>
    repeat (first | exact rk_pure _ | exact hr _ |
      refine rk_bind (hr _) fun _ => ?_ | refine rk_bind (rk_mapM hr _) fun _ => ?_ |
      refine rk_bind (hj _ _) fun _ => ?_ | refine rk_bind (rk_liftR _) fun _ => ?_)
  all_goals exact fun st x st' _ e => by simp at e

theorem rk_rewriteInputGo : ∀ ned : Need, RK (rewriteInputGo rr ned)
  | Need.none => rk_pure _
  | Need.this r => rk_bind (hr r) fun _ => rk_pure _
  | Need.pair p q => rk_bind (rk_rewriteInputGo p) fun _ => rk_bind (rk_rewriteInputGo q) fun _ => rk_pure _
  | Need.both r h t => rk_bind (hr r) fun _ => rk_bind (rk_rewriteInputGo h) fun _ =>
      rk_bind (rk_rewriteInputGo t) fun _ => rk_pure _

end Rewrite

/-! ## The renamed parameters are distinct -/

/-- Two lists related position by position (`F2`, not in core). -/
inductive F2 (R : Nat → Nat → Prop) : List Nat → List Nat → Prop
  | nil : F2 R [] []
  | cons {a b : Nat} {l l' : List Nat} : R a b → F2 R l l' → F2 R (a :: l) (b :: l')

/-- `unproxy` is injective on a list whose image is distinct. -/
theorem inj_on_of_nodup_map {u : Nat → Nat} :
    ∀ (l : List Nat), (l.map u).Nodup → ∀ a ∈ l, ∀ b ∈ l, u a = u b → a = b
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem hb') h.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem ha') h.1
    · exact inj_on_of_nodup_map l h.2 a ha' b hb' e

/-- **The parameters of the map path without `run`**: each is the number the map holds at the end
for its (unproxied) register, and the map grows. -/
theorem rewriteParF_spec {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat} :
    ∀ (par : List Nat) (st : Nat × Map Nat) (out : List Nat) (st' : Nat × Map Nat), RenInj st →
      rewritePar (rer cond proxies false ren) par st = some (out, st') →
      RenInj st' ∧ (∀ a v, HoonMap.get st.2 a = some v → HoonMap.get st'.2 a = some v) ∧
        F2 (fun r w => HoonMap.get st'.2 (if proxies then unproxy cond r else r) = some w) par out
  | [], st, out, st', h, e => by
    simp only [rewritePar, List.mapM_nil, pureR_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, fun _ _ h => h, F2.nil⟩
  | a :: par, st, out, st', h, e => by
    simp only [rewritePar, List.mapM_cons, bindR_apply, pureR_apply, Option.bind_eq_some_iff] at e
    obtain ⟨⟨v, s1⟩, e1, ⟨vs, s2⟩, e2, e⟩ := e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h1, g1, v1⟩ := rerF_spec e1 h
    obtain ⟨h2, g2, v2⟩ := rewriteParF_spec par s1 vs s2 h1 e2
    exact ⟨h2, fun a v ha => g2 a v (g1 a v ha), F2.cons (g2 _ _ v1) v2⟩

/-- Two lists related by an injective relation: the second is distinct when the first is. -/
theorem nodup_of_forall₂ {R : Nat → Nat → Prop} :
    ∀ (par out : List Nat), F2 R par out → (∀ a b v, a ∈ par → b ∈ par → R a v → R b v → a = b) →
      par.Nodup → out.Nodup
  | _, _, F2.nil, _, _ => List.nodup_nil
  | a :: par, v :: out, F2.cons hv hr, hi, hn => by
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun hm => ?_, nodup_of_forall₂ par out hr (fun x y w hx hy => hi x y w (List.mem_cons_of_mem _ hx)
      (List.mem_cons_of_mem _ hy)) hn.2⟩
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ par, R b v := by
      clear hi hn hv
      induction hr with
      | nil => cases hm
      | cons h1 _ ih =>
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨_, List.mem_cons_self, h1⟩
        · obtain ⟨b, hb, h⟩ := ih hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
    have := hi a b v List.mem_cons_self (List.mem_cons_of_mem _ hb) hv hb'
    subst this; exact hn.1 hb

/-- **The renamed parameters of a block are distinct** (both values of `run`), from the proxy fact
of the block (with `ren` injective at `run`). -/
theorem rewritePar_nodup {cond : Map (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat}
    (hren : run = true → Inj ren) {par : List Nat} (hu : (par.map (unproxy cond)).Nodup)
    {st : Nat × Map Nat} {out : List Nat} {st' : Nat × Map Nat} (h : RenInj st)
    (e : rewritePar (rer cond proxies run ren) par st = some (out, st')) : out.Nodup := by
  have hp : par.Nodup := List.Pairwise.of_map _ (fun a b h e => h (congrArg _ e)) hu
  have hui : ∀ a b, a ∈ par → b ∈ par → (if proxies then unproxy cond a else a) =
      (if proxies then unproxy cond b else b) → a = b := fun a b ha hb hab => by
    cases proxies
    · exact hab
    · exact inj_on_of_nodup_map _ hu a ha b hb hab
  cases run
  · obtain ⟨h', -, hf⟩ := rewriteParF_spec par st out st' h e
    exact nodup_of_forall₂ _ _ hf (fun a b v ha hb hva hvb => hui a b ha hb (h'.1 _ _ v hva hvb)) hp
  · rw [rewritePar, mapM_stateless (fun a st => rerT_apply cond proxies ren a st)] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact List.pairwise_map.2 (hp.imp_of_mem fun ha hb hab e => hab (hui _ _ ha hb (hren rfl _ _ e)))

/-! ## The two paths -/

/-- A block of the map path: its parameters are distinct, and the numbering stays injective. -/
theorem rewriteBlob_parNodup {cond : Map (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat}
    (hren : run = true → Inj ren) (bs : Map Blob) {b : Blob} (hu : (b.par.map (unproxy cond)).Nodup)
    {st : Nat × Map Nat} {x : Blob × (Nat × Map Nat)} (h : RenInj st)
    (e : rewriteBlob (rer cond proxies run ren) bs b st = some x) : x.1.par.Nodup ∧ RenInj x.2 := by
  have hr : ∀ a, RK (rer cond proxies run ren a : RM Map Nat) := rk_rer cond proxies run ren
  have e' : ((rewritePar (rer cond proxies run ren) b.par st).bind fun x =>
      (rewriteBody (rer cond proxies run ren) b.body x.2).bind fun y =>
        (rewriteFin (rer cond proxies run ren) bs b.fin y.2).bind fun z =>
          some ((⟨x.1, y.1, z.1⟩ : Blob), z.2)) = some x := e
  clear e
  have e := e'
  obtain ⟨⟨par1, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨body1, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨fin1, s3⟩, e3, e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  have k1 : RenInj s1 := rk_mapM hr b.par st _ _ h e1
  exact ⟨rewritePar_nodup hren hu h e1,
    rk_rewriteFin hr bs b.fin s2 _ _ (rk_rewriteBody hr b.body s1 _ _ k1 e2) e3⟩

variable [HoonMapKeys Map]

/-- The fold of the renaming path keeps `ParNodup`, at an injective renaming. -/
theorem renameBlocks_parNodup {bs : Map Blob} {ren : Nat → Nat} (hi : Inj ren) (hP : Opt.ParNodup bs)
    {new : Map Blob} (h : renameBlocks bs ren = some new) : Opt.ParNodup new := by
  unfold renameBlocks at h
  refine foldlBind_inv (I := fun m : Map Blob => Opt.ParNodup m) (fun k m m' hm hs => ?_)
    (HoonMapKeys.keys bs) (some HoonMap.empty) (fun b hb => by
      cases hb; intro o b hb; rw [HoonMap.get_empty] at hb; cases hb) new h
  revert hs
  refine bind_all (Q := fun m' : Map Blob => Opt.ParNodup m') (fun b hb m' => ?_) m'
  unfold keepBlock
  split
  · intro hk; cases hk; exact hm
  · intro hk
    cases e : chaseFin bs ren b.fin with
    | none => rw [e] at hk; cases hk
    | some fin =>
      rw [e] at hk; cases hk
      intro o b1 hb1
      simp only [HoonMap.get_put] at hb1
      split at hb1
      · cases hb1; exact List.Pairwise.map _ (fun x y h e => h (hi x y e)) (hP k b hb)
      · exact hm o b1 hb1

/-- The fold of the map path keeps `ParNodup`, from the proxy fact. -/
theorem mapBlocks_parNodup {cond : Map (Nat × List Nat)} {proxies run : Bool} {ren : Nat → Nat}
    (hren : run = true → Inj ren) {bs : Map Blob} (hU : ParNodupU cond bs) {st0 : Nat × Map Nat}
    (h0 : RenInj st0) {new : Map Blob} (h : mapBlocks (rer cond proxies run ren) bs st0 = some new) :
    Opt.ParNodup new := by
  unfold mapBlocks at h
  obtain ⟨⟨new', st'⟩, h2, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  refine (foldlBind_inv (I := fun p : Map Blob × (Nat × Map Nat) => Opt.ParNodup p.1 ∧ RenInj p.2)
    (fun k p p' hp hs => ?_) (HoonMapKeys.keys bs) (some (HoonMap.empty, st0))
    (fun b hb => by
      cases hb
      exact ⟨(fun o b hb => by rw [HoonMap.get_empty] at hb; cases hb), h0⟩)
    (new', st') h2).1
  obtain ⟨m, st⟩ := p
  dsimp only at hs
  revert hs
  refine bind_all (Q := fun p' : Map Blob × (Nat × Map Nat) => Opt.ParNodup p'.1 ∧ RenInj p'.2)
    (fun b hb p' => ?_) p'
  split
  · intro hk; cases hk; exact hp
  · intro hk
    cases e : rewriteBlob (rer cond proxies run ren) bs b st with
    | none => rw [e] at hk; cases hk
    | some x =>
      rw [e] at hk; cases hk
      obtain ⟨hn, hs⟩ := rewriteBlob_parNodup hren bs (hU k b hb) hp.2 e
      refine ⟨fun o b1 hb1 => ?_, hs⟩
      simp only [HoonMap.get_put] at hb1
      split at hb1
      · cases hb1; exact hn
      · exact hp.1 o b1 hb1

/-- **`+to-straight` keeps `ParNodup`**, on both of its paths, from the proxy fact of the blocks. -/
theorem toStraightF_parNodup {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need} {o : Nat}
    {c : Straight Map} (hU : ParNodupU cond blocks) (h : toStraightF cond blocks ned o = some c) :
    Opt.ParNodup c.blocks := by
  unfold toStraightF at h
  simp only at h
  cases hst : HoonMap.get blocks o with
  | none => rw [hst] at h; cases h
  | some start =>
  rw [hst, Option.bind_some] at h
  generalize hbs : HoonMap.put (HoonMap.del blocks o) 0 start = bs at h
  have hUb : ParNodupU cond bs := fun k b hb => by
    rw [← hbs, HoonMap.get_put] at hb
    split at hb
    · cases hb; exact hU o _ hst
    · rw [HoonMap.get_del] at hb
      split at hb
      · cases hb
      · exact hU k b hb
  revert h
  refine bind_all (Q := fun c : Straight Map => Opt.ParNodup c.blocks) (fun x hx c => ?_) c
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
    exact renameBlocks_parNodup (renReg_inj _ _)
      (fun k b hb => List.Pairwise.of_map _ (fun a b h e => h (congrArg _ e)) (hUb k b hb)) h2
  · intro h
    obtain ⟨new, h2, e2⟩ := Option.map_eq_some_iff.mp h
    cases e2
    exact mapBlocks_parNodup (fun _ => renReg_inj _ _) hUb hin h2

#check @parNodupU_of
#check @rk_rewriteFin
#check @rewriteParF_spec
#check @rewritePar_nodup
#check @renameBlocks_parNodup
#check @mapBlocks_parNodup
#check @toStraightF_parNodup
#print axioms toStraightF_parNodup

/-- **The end at `~`** (`finPes` at no pessimization): `ParNodup` of the straight from `ParNodup` of
the state and no parameter a proxy register (both executed at the 483: `RawStRunCheck`, mode `128`,
and `TotInvGenCheck`). -/
theorem finPes_none_parNodup {ring : Bell → Option Noun} {ned : Need} {o : Nat} {g : Gen Map} {c : Straight Map}
    (hP : Opt.ParNodup g.blocks)
    (hK : ∀ k b, HoonMap.get g.blocks k = some b → ∀ r ∈ b.par, HoonMap.get g.cond r = Option.none)
    (h : finPes ring Option.none ned o g = some c) : Opt.ParNodup c.blocks :=
  toStraightF_parNodup (parNodupU_of hP hK) h

#check @finPes_none_parNodup

end Comp
end SkaModel
end Formalization
