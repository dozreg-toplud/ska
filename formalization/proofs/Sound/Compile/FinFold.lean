import proofs.Sound.Compile.FinHop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # What `+to-straight` makes of the blocks

`toStraightF` (`proofs/Model/Ska/ToStraight.lean`) has three ways through the blocks: the renaming path (the inputs
are a run of registers, no proxy), the map path with a stateless `+rer` (a run, proxies), and the map path that
numbers the registers afresh in the order it meets them.  This file gives ONE description of the three
(`toStraightF_spec`): for an injective `ρ` that sends the registers of the input need, in order, to `0, 1, ..`, the
blocks of the straight are the kept blocks of the code (block `o` moved to 0), every register read through
`unproxy` and then `ρ`, every terminator chased (`Chased`, `FinHop.lean`).

The map path threads a state (`re-gen`, the map `m`); a block is rewritten with the state of its time.  `RwOK`
says of a step: whatever renaming `F` AGREES with the state after the step agrees with the state before, and the
product is the input renamed by `F`.  So the last state names one renaming for all blocks. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The state of the map path. -/
abbrev RSt := Nat × TM Nat

theorem bindR_apply {α β : Type} (x : RM TM α) (f : α → RM TM β) (st : RSt) :
    (x >>= f) st = (x st).bind fun p => f p.1 p.2 := rfl

/-! ## 1. Steps of the map path -/

section Rw
variable {Inv : RSt → Prop} {Agr : (Nat → Nat) → RSt → Prop}

/-- A step of the map path keeps the invariant of the state, only adds to what a renaming must agree with, and
its product meets `spec` for every renaming that agrees with the state after it. -/
def RwOK (Inv : RSt → Prop) (Agr : (Nat → Nat) → RSt → Prop) {β : Type} (x : RM TM β)
    (spec : (Nat → Nat) → β → Prop) : Prop :=
  ∀ st y st', x st = some (y, st') → Inv st → Inv st' ∧ (∀ F, Agr F st' → Agr F st) ∧ ∀ F, Agr F st' → spec F y

theorem RwOK.pure {β : Type} (a : β) {spec : (Nat → Nat) → β → Prop} (h : ∀ F, spec F a) :
    RwOK Inv Agr (pure a : RM TM β) spec := by
  intro st y st' e hi
  have e' : some (a, st) = some (y, st') := e
  cases e'
  exact ⟨hi, fun _ h => h, fun F _ => h F⟩

theorem RwOK.bind {α β : Type} {x : RM TM α} {f : α → RM TM β} {s1 : (Nat → Nat) → α → Prop}
    {s : (Nat → Nat) → β → Prop} (hx : RwOK Inv Agr x s1)
    (hf : ∀ a, RwOK Inv Agr (f a) (fun F y => s1 F a → s F y)) : RwOK Inv Agr (x >>= f) s := by
  intro st y st' e hi
  rw [bindR_apply] at e
  cases e1 : x st with
  | none => rw [e1] at e; cases e
  | some p =>
    obtain ⟨a, st1⟩ := p
    rw [e1] at e
    have e2 : f a st1 = some (y, st') := e
    obtain ⟨i1, a1, sp1⟩ := hx st a st1 e1 hi
    obtain ⟨i2, a2, sp2⟩ := hf a st1 y st' e2 i1
    exact ⟨i2, fun F h => a1 F (a2 F h), fun F h => sp2 F h (sp1 F (a2 F h))⟩

theorem RwOK.mono {β : Type} {x : RM TM β} {s s' : (Nat → Nat) → β → Prop} (h : RwOK Inv Agr x s)
    (hs : ∀ F y, s F y → s' F y) : RwOK Inv Agr x s' := by
  intro st y st' e hi
  obtain ⟨i, a, sp⟩ := h st y st' e hi
  exact ⟨i, a, fun F hF => hs F y (sp F hF)⟩

theorem RwOK.mapM {α β : Type} {g : α → RM TM β} {h : (Nat → Nat) → α → β}
    (hg : ∀ a, RwOK Inv Agr (g a) (fun F y => y = h F a)) :
    ∀ l : List α, RwOK Inv Agr (l.mapM g) (fun F ys => ys = l.map (h F))
  | [] => by
    rw [List.mapM_nil]
    exact RwOK.pure _ fun _ => rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact RwOK.bind (hg a) fun b => RwOK.bind (RwOK.mapM hg l) fun bs =>
      RwOK.pure _ fun F e1 e2 => by rw [e1, e2]; rfl

theorem RwOK.lift {β : Type} (x : Option β) : RwOK Inv Agr (liftR x : RM TM β) (fun _ y => x = some y) := by
  intro st y st' e hi
  cases x with
  | none => cases e
  | some a =>
    have e' : some (a, st) = some (y, st') := e
    cases e'
    exact ⟨hi, fun _ h => h, fun _ _ => rfl⟩

variable {rr : Nat → RM TM Nat} {pre : Nat → Nat}
  (hrr : ∀ r, RwOK Inv Agr (rr r) (fun F v => v = F (pre r)))
include hrr

theorem rw1 {β : Type} (k : Nat → β) (x : Nat) :
    RwOK Inv Agr (do let a ← rr x; pure (k a)) (fun F y => y = k (F (pre x))) :=
  RwOK.bind (hrr x) fun a => RwOK.pure _ fun F e => by rw [e]

theorem rw2 {β : Type} (k : Nat → Nat → β) (x y : Nat) :
    RwOK Inv Agr (do let a ← rr x; let b ← rr y; pure (k a b)) (fun F z => z = k (F (pre x)) (F (pre y))) :=
  RwOK.bind (hrr x) fun a => RwOK.bind (hrr y) fun b => RwOK.pure _ fun F e2 e1 => by rw [e1, e2]

theorem rw3 {β : Type} (k : Nat → Nat → Nat → β) (x y z : Nat) :
    RwOK Inv Agr (do let a ← rr x; let b ← rr y; let c ← rr z; pure (k a b c))
      (fun F w => w = k (F (pre x)) (F (pre y)) (F (pre z))) :=
  RwOK.bind (hrr x) fun a => RwOK.bind (hrr y) fun b => RwOK.bind (hrr z) fun c =>
    RwOK.pure _ fun F e3 e2 e1 => by rw [e1, e2, e3]

theorem rwPar (par : List Nat) : RwOK Inv Agr (rewritePar rr par) (fun F ys => ys = par.map (F ∘ pre)) :=
  RwOK.mapM (h := fun F a => F (pre a)) hrr par

theorem rwL {β : Type} (k : List Nat → β) (v : List Nat) :
    RwOK Inv Agr (do let v1 ← rewritePar rr v; pure (k v1)) (fun F z => z = k (v.map (F ∘ pre))) :=
  RwOK.bind (rwPar hrr v) fun v1 => RwOK.pure _ fun F e => by rw [e]

theorem rwL1 {β : Type} (k : List Nat → Nat → β) (v : List Nat) (d : Nat) :
    RwOK Inv Agr (do let v1 ← rewritePar rr v; let d1 ← rr d; pure (k v1 d1))
      (fun F z => z = k (v.map (F ∘ pre)) (F (pre d))) :=
  RwOK.bind (rwPar hrr v) fun v1 => RwOK.bind (hrr d) fun d1 => RwOK.pure _ fun F e2 e1 => by rw [e1, e2]

theorem rwOp : ∀ p : Pole, RwOK Inv Agr (rewriteOp rr p) (fun F p' => p' = renPole (F ∘ pre) p)
  | Pole.imm n d => rw1 hrr (fun a => Pole.imm n a) d
  | Pole.mov s d => rw2 hrr (fun a b => Pole.mov a b) s d
  | Pole.inc s d => rw2 hrr (fun a b => Pole.inc a b) s d
  | Pole.con h t d => rw3 hrr (fun a b c => Pole.con a b c) h t d
  | Pole.hed s d => rw2 hrr (fun a b => Pole.hed a b) s d
  | Pole.tal s d => rw2 hrr (fun a b => Pole.tal a b) s d
  | Pole.cel p => rw1 hrr (fun a => Pole.cel a) p
  | Pole.lob p => rw1 hrr (fun a => Pole.lob a) p
  | Pole.equ l r => rw2 hrr (fun a b => Pole.equ a b) l r
  | Pole.hsp n f => RwOK.pure _ fun _ => rfl
  | Pole.hse n f => RwOK.pure _ fun _ => rfl
  | Pole.hdp n p f => rw1 hrr (fun a => Pole.hdp n a f) p
  | Pole.hde n p f => rw1 hrr (fun a => Pole.hde n a f) p
  | Pole.hmp a v f => rwL hrr (fun v1 => Pole.hmp a v1 f) v
  | Pole.htp n p f => rw1 hrr (fun a => Pole.htp n a f) p
  | Pole.hcp n f => RwOK.pure _ fun _ => rfl
  | Pole.hte => RwOK.pure _ fun _ => rfl
  | Pole.spy e p d => rw3 hrr (fun a b c => Pole.spy a b c) e p d
  | Pole.nok u f d => rw3 hrr (fun a b c => Pole.nok a b c) u f d
  | Pole.cal a v d => rwL1 hrr (fun v1 d1 => Pole.cal a v1 d1) v d
  | Pole.caf a v d n => rwL1 hrr (fun v1 d1 => Pole.caf a v1 d1 n) v d
  | Pole.cam a v d k => rwL1 hrr (fun v1 d1 => Pole.cam a v1 d1 k) v d
  | Pole.csl a s d => rw2 hrr (fun x y => Pole.csl a x y) s d
  | Pole.csf a s d n => rw2 hrr (fun x y => Pole.csf a x y n) s d
  | Pole.csm a s d k => rw2 hrr (fun x y => Pole.csm a x y k) s d
  | Pole.rtl i d => rw1 hrr (fun a => Pole.rtl i a) d

theorem rwBody (body : List Pole) :
    RwOK Inv Agr (rewriteBody rr body) (fun F ys => ys = body.map (renPole (F ∘ pre))) :=
  RwOK.mapM (h := fun F p => renPole (F ∘ pre) p) (rwOp hrr) body

theorem rwArgs (j : Jmp) : RwOK Inv Agr (rewriteArgs rr j) (fun F j' => j' = renJmp (F ∘ pre) j) := by
  unfold rewriteArgs
  by_cases h : j.args = []
  · rw [ite_eq_left h]
    exact RwOK.pure _ fun F => (renJmp_nil _ h).trans (by obtain ⟨a, t⟩ := j; cases h; rfl) |>.symm
  · rw [ite_eq_right h]
    refine RwOK.bind (RwOK.mapM (h := fun F a => a.map (F ∘ pre)) (fun a => ?_) j.args) fun args1 =>
      RwOK.pure _ fun F e => by rw [e]; rfl
    cases a with
    | none => exact RwOK.pure _ fun _ => rfl
    | some r => exact RwOK.bind (hrr r) fun r1 => RwOK.pure _ fun F e => by rw [e]; rfl

theorem rwJump (bs : TM Blob) (br : Bool) (j : Jmp) :
    RwOK Inv Agr (do let j ← liftR (chase bs br j); rewriteArgs rr j)
      (fun F j' => ∃ jc, chase bs br j = some jc ∧ j' = renJmp (F ∘ pre) jc) :=
  RwOK.bind (RwOK.lift _) fun jc => (rwArgs hrr jc).mono fun F y e h => ⟨jc, h, e⟩

theorem rwFin (bs : TM Blob) : ∀ fin : Termin,
    RwOK Inv Agr (rewriteFin rr bs fin) (fun F f => chaseFin bs (F ∘ pre) fin = some f)
  | Termin.clq s z o =>
    RwOK.bind (hrr s) fun s1 => RwOK.bind (rwJump hrr bs true z) fun z1 => RwOK.bind (rwJump hrr bs true o) fun o1 =>
      RwOK.pure _ fun F ho hz hs => by
        obtain ⟨zc, hzc, rfl⟩ := hz
        obtain ⟨oc, hoc, rfl⟩ := ho
        subst hs
        simp only [chaseFin, hzc, hoc, Option.bind_some]; rfl
  | Termin.eqq l r z o =>
    RwOK.bind (hrr l) fun l1 => RwOK.bind (hrr r) fun r1 => RwOK.bind (rwJump hrr bs true z) fun z1 =>
      RwOK.bind (rwJump hrr bs true o) fun o1 => RwOK.pure _ fun F ho hz hr hl => by
        obtain ⟨zc, hzc, rfl⟩ := hz
        obtain ⟨oc, hoc, rfl⟩ := ho
        subst hr; subst hl
        simp only [chaseFin, hzc, hoc, Option.bind_some]; rfl
  | Termin.brn s z o =>
    RwOK.bind (hrr s) fun s1 => RwOK.bind (rwJump hrr bs true z) fun z1 => RwOK.bind (rwJump hrr bs true o) fun o1 =>
      RwOK.pure _ fun F ho hz hs => by
        obtain ⟨zc, hzc, rfl⟩ := hz
        obtain ⟨oc, hoc, rfl⟩ := ho
        subst hs
        simp only [chaseFin, hzc, hoc, Option.bind_some]; rfl
  | Termin.brz s z o =>
    RwOK.bind (hrr s) fun s1 => RwOK.bind (rwJump hrr bs true z) fun z1 => RwOK.bind (rwJump hrr bs true o) fun o1 =>
      RwOK.pure _ fun F ho hz hs => by
        obtain ⟨zc, hzc, rfl⟩ := hz
        obtain ⟨oc, hoc, rfl⟩ := ho
        subst hs
        simp only [chaseFin, hzc, hoc, Option.bind_some]; rfl
  | Termin.hop t =>
    RwOK.bind (rwJump hrr bs false t) fun t1 => RwOK.pure _ fun F ht => by
      obtain ⟨tc, htc, rfl⟩ := ht
      simp only [chaseFin, htc, Option.bind_some]
  | Termin.jmp a v => RwOK.bind (rwPar hrr v) fun v1 => RwOK.pure _ fun F e => by rw [e]; rfl
  | Termin.jmf a v n => RwOK.bind (rwPar hrr v) fun v1 => RwOK.pure _ fun F e => by rw [e]; rfl
  | Termin.jsp a s => RwOK.bind (hrr s) fun s1 => RwOK.pure _ fun F e => by rw [e]; rfl
  | Termin.jsf a s n => RwOK.bind (hrr s) fun s1 => RwOK.pure _ fun F e => by rw [e]; rfl
  | Termin.don s => RwOK.bind (hrr s) fun s1 => RwOK.pure _ fun F e => by rw [e]; rfl
  | Termin.dox v n =>
    RwOK.bind (rwPar hrr v) fun v1 => by
      by_cases hv : v1 = []
      · simp only [ite_eq_left hv]
        exact (RwOK.lift _).mono fun F y e => by cases e
      · simp only [ite_eq_right hv]
        exact RwOK.pure _ fun F e => by
          cases v with
          | nil => exact absurd e hv
          | cons r v => rw [e]; rfl
  | Termin.bom Option.none => RwOK.pure _ fun _ => rfl
  | Termin.bom (some x) =>
    RwOK.bind (RwOK.lift _) fun j => RwOK.pure _ fun F e => by simp only [chaseFin, e, Option.bind_some]
  | Termin.lti _ _ _ _ => fun st y st' e _ => by cases e

/-- What the map path makes of a block: the block read through `F ∘ pre`, its terminator chased. -/
theorem rwBlob (bs : TM Blob) (b : Blob) :
    RwOK Inv Agr (rewriteBlob rr bs b) (fun F b1 => ∃ f, chaseFin bs (F ∘ pre) b.fin = some f ∧
      b1 = ⟨b.par.map (F ∘ pre), b.body.map (renPole (F ∘ pre)), f⟩) :=
  RwOK.bind (rwPar hrr b.par) fun par1 => RwOK.bind (rwBody hrr b.body) fun body1 =>
    RwOK.bind (rwFin hrr bs b.fin) fun fin1 => RwOK.pure _ fun F hf hb hp => ⟨fin1, hf, by rw [hp, hb]⟩

end Rw

/-! ## 2. The folds over the blocks -/

/-- The block `k` of `new` is what `Chased` asks, under the renaming `G`. -/
def GoodB (bs new : TM Blob) (G : Nat → Nat) (k : Nat) : Prop :=
  ∀ b, HoonMap.get bs k = some b → (k = 0 ∨ bypassable true b = false) →
    ∃ f, chaseFin bs G b.fin = some f ∧ HoonMap.get new k = some ⟨b.par.map G, b.body.map (renPole G), f⟩

theorem foldl_none {α : Type} (f : Option α → Nat → Option α) (hf : ∀ k, f none k = none) :
    ∀ ks : List Nat, ks.foldl f none = none
  | [] => rfl
  | k :: ks => by rw [List.foldl_cons, hf, foldl_none f hf ks]

theorem chased_of_good {bs new : TM Blob} {G : Nat → Nat}
    (h : ∀ k, k ∈ HoonMapKeys.keys bs → GoodB bs new G k) : Chased bs new G := by
  intro k b hb hk
  exact h k ((HoonMapKeys.mem_keys bs k).2 (by rw [hb]; rfl)) b hb hk

/-- One step of the fold of the map path. -/
def mapStep (rr : Nat → RM TM Nat) (bs : TM Blob) (acc : Option (TM Blob × RSt)) (k : Nat) :
    Option (TM Blob × RSt) :=
  acc.bind fun (new, st) =>
    (HoonMap.get bs k).bind fun b =>
      if k ≠ 0 ∧ bypassable true b then some (new, st) else
      (rewriteBlob rr bs b st).map fun (b1, st1) => (HoonMap.put new k b1, st1)

theorem mapBlocks_eq (rr : Nat → RM TM Nat) (bs : TM Blob) (st0 : RSt) :
    mapBlocks rr bs st0 = ((HoonMapKeys.keys bs).foldl (mapStep rr bs) (some (HoonMap.empty, st0))).map Prod.fst :=
  rfl

section Fold
variable {Inv : RSt → Prop} {Agr : (Nat → Nat) → RSt → Prop} {rr : Nat → RM TM Nat} {pre : Nat → Nat}
  (hrr : ∀ r, RwOK Inv Agr (rr r) (fun F v => v = F (pre r))) (bs : TM Blob)
include hrr

theorem mapFold_spec : ∀ (ks : List Nat) (new : TM Blob) (st : RSt) (res : TM Blob × RSt),
    ks.foldl (mapStep rr bs) (some (new, st)) = some res → Inv st →
    Inv res.2 ∧ (∀ F, Agr F res.2 → Agr F st) ∧
      ∀ F, Agr F res.2 → ∀ k, (k ∈ ks ∨ GoodB bs new (F ∘ pre) k) → GoodB bs res.1 (F ∘ pre) k
  | [], new, st, res, h, hi => by
    cases h
    exact ⟨hi, fun _ h => h, fun F _ k hk => hk.elim (fun h => by cases h) id⟩
  | k0 :: ks, new, st, res, h, hi => by
    rw [List.foldl_cons] at h
    have h' : ks.foldl (mapStep rr bs) ((HoonMap.get bs k0).bind fun b =>
        if k0 ≠ 0 ∧ bypassable true b = true then some (new, st) else
        (rewriteBlob rr bs b st).map fun p => (HoonMap.put new k0 p.1, p.2)) = some res := h
    cases hb : HoonMap.get bs k0 with
    | none =>
      rw [hb] at h'
      rw [Option.bind_none, foldl_none _ (fun _ => rfl)] at h'
      cases h'
    | some b0 =>
      rw [hb] at h'
      simp only [Option.bind_some] at h'
      by_cases hsk : k0 ≠ 0 ∧ bypassable true b0 = true
      · rw [ite_eq_left hsk] at h'
        obtain ⟨i, a, g⟩ := mapFold_spec ks new st res h' hi
        refine ⟨i, a, fun F hF k hk => g F hF k ?_⟩
        rcases hk with hk | hk
        · rcases List.mem_cons.1 hk with rfl | hk
          · right
            intro b hb' hkept
            rw [hb] at hb'
            cases hb'
            rcases hkept with e | e
            · exact absurd e hsk.1
            · rw [hsk.2] at e; cases e
          · exact Or.inl hk
        · exact Or.inr hk
      · rw [ite_eq_right hsk] at h'
        cases hr : rewriteBlob rr bs b0 st with
        | none =>
          rw [hr] at h'
          rw [Option.map_none, foldl_none _ (fun _ => rfl)] at h'
          cases h'
        | some p =>
          obtain ⟨b1, st1⟩ := p
          rw [hr] at h'
          simp only [Option.map_some] at h'
          obtain ⟨i1, a1, sp1⟩ := rwBlob hrr bs b0 st b1 st1 hr hi
          obtain ⟨i, a, g⟩ := mapFold_spec ks (HoonMap.put new k0 b1) st1 res h' i1
          refine ⟨i, fun F hF => a1 F (a F hF), fun F hF k hk => g F hF k ?_⟩
          by_cases e : k = k0
          · right
            subst e
            intro b hb' _
            rw [hb] at hb'
            cases hb'
            obtain ⟨f, hf, rfl⟩ := sp1 F (a F hF)
            exact ⟨f, hf, by rw [HoonMap.get_put, ite_eq_left rfl]⟩
          · rcases hk with hk | hk
            · rcases List.mem_cons.1 hk with rfl | hk
              · exact absurd rfl e
              · exact Or.inl hk
            · right
              intro b hb' hkept
              obtain ⟨f, hf, hg⟩ := hk b hb' hkept
              exact ⟨f, hf, by rw [HoonMap.get_put, ite_eq_right e]; exact hg⟩

/-- **The map path**: for every renaming that agrees with the last state, the blocks are the kept blocks chased. -/
theorem mapBlocks_spec {st0 : RSt} {new : TM Blob} (h : mapBlocks rr bs st0 = some new) (hi : Inv st0) :
    ∃ stN, Inv stN ∧ (∀ F, Agr F stN → Agr F st0) ∧ ∀ F, Agr F stN → Chased bs new (F ∘ pre) := by
  rw [mapBlocks_eq] at h
  cases hf : (HoonMapKeys.keys bs).foldl (mapStep rr bs) (some (HoonMap.empty, st0)) with
  | none => rw [hf] at h; cases h
  | some res =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨i, a, g⟩ := mapFold_spec hrr bs _ _ _ res hf hi
    exact ⟨res.2, i, a, fun F hF => chased_of_good fun k hk => g F hF k (Or.inl hk)⟩

end Fold

/-- One step of the fold of the renaming path. -/
def renStep (bs : TM Blob) (ren : Nat → Nat) (acc : Option (TM Blob)) (k : Nat) : Option (TM Blob) :=
  acc.bind fun new =>
    (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
      match kb with
      | Option.none => new
      | some b1 => HoonMap.put new k b1

theorem renFold_spec (bs : TM Blob) (ren : Nat → Nat) : ∀ (ks : List Nat) (new res : TM Blob),
    ks.foldl (renStep bs ren) (some new) = some res →
    ∀ k, (k ∈ ks ∨ GoodB bs new ren k) → GoodB bs res ren k
  | [], new, res, h, k, hk => by
    cases h
    exact hk.elim (fun h => by cases h) id
  | k0 :: ks, new, res, h, k, hk => by
    rw [List.foldl_cons] at h
    have h' : ks.foldl (renStep bs ren) ((HoonMap.get bs k0).bind fun b => (keepBlock bs ren k0 b).map fun kb =>
        match kb with
        | Option.none => new
        | some b1 => HoonMap.put new k0 b1) = some res := h
    cases hb : HoonMap.get bs k0 with
    | none =>
      rw [hb] at h'
      rw [Option.bind_none, foldl_none _ (fun _ => rfl)] at h'
      cases h'
    | some b0 =>
      rw [hb] at h'
      simp only [Option.bind_some] at h'
      unfold keepBlock at h'
      by_cases hsk : k0 ≠ 0 ∧ bypassable true b0 = true
      · rw [ite_eq_left hsk] at h'
        refine renFold_spec bs ren ks new res h' k ?_
        rcases hk with hk | hk
        · rcases List.mem_cons.1 hk with rfl | hk
          · right
            intro b hb' hkept
            rw [hb] at hb'
            cases hb'
            rcases hkept with e | e
            · exact absurd e hsk.1
            · rw [hsk.2] at e; cases e
          · exact Or.inl hk
        · exact Or.inr hk
      · rw [ite_eq_right hsk] at h'
        cases hc : chaseFin bs ren b0.fin with
        | none =>
          rw [hc] at h'
          rw [Option.map_none, Option.map_none, foldl_none _ (fun _ => rfl)] at h'
          cases h'
        | some f =>
          rw [hc] at h'
          simp only [Option.map_some] at h'
          refine renFold_spec bs ren ks _ res h' k ?_
          by_cases e : k = k0
          · right
            subst e
            intro b hb' _
            rw [hb] at hb'
            cases hb'
            exact ⟨f, hc, by rw [HoonMap.get_put, ite_eq_left rfl]⟩
          · rcases hk with hk | hk
            · rcases List.mem_cons.1 hk with rfl | hk
              · exact absurd rfl e
              · exact Or.inl hk
            · right
              intro b hb' hkept
              obtain ⟨f', hf, hg⟩ := hk b hb' hkept
              exact ⟨f', hf, by rw [HoonMap.get_put, ite_eq_right e]; exact hg⟩

/-- **The renaming path**: the blocks are the kept blocks chased. -/
theorem renameBlocks_spec {bs : TM Blob} {ren : Nat → Nat} {new : TM Blob} (h : renameBlocks bs ren = some new) :
    Chased bs new ren :=
  chased_of_good fun k hk => renFold_spec bs ren _ _ new h k (Or.inl hk)

end Formalization.SkaModel.RunSpec
