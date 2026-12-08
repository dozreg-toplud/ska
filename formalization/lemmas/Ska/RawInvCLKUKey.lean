import lemmas.Ska.TotInvSoftReq
import lemmas.Compiler.CompRunSoftLift2
import lemmas.Ska.TotInvUnproxy

/-!
# The count over the keys of `cond`: `keyDK` (track K1)

`KeyDefFree` (`TotInvUnproxy.lean`: no register with a definition is a key of `cond`) is the
potential at most one over the measure `keyDK K g y = defD g y + keyI K g y`, where `keyI K g y` is
`1` when `y` is a key of `g.cond` or a remembered key (`K y`).  A key is counted like a definition,
so no register is both.

The run reads `cond` twice at each `%6` on `%next` (the snapshots `condBefore`, `condBetween`), and
`+sect` puts into `cond` at the keys of `condBetween` the branches made.  The count cannot see that
those keys are still keys when `+sect` runs (the first branch is abstract), so the run is counted
over the family `keyDK` (`dFam_keyDK`): the first branch and `+sect` at `keyDK (remK K cw)`, which
remembers the keys of the snapshot (`kur_bindRem`, `RawInvCLKURun.lean`).

* `keyI`, **`keyDK`**, **`dFam_keyDK`**; `kur_keyOfKC`: a step that keeps `cond` counts at `keyDK` from
  its count at `defD`.
* `sectThread_keys`: every key after the threading of `+sect` is a key before or a key of `cW`.
* **`dAx_keyDK`**: the primitives at `keyDK` (`+proxy` makes a fresh key).
* `kur_ofSimS`: a soft step at the empty soft map counts its `CM` twin; **`kuSteps_keyDK`**: the local
  steps at `keyDK` (`+collapse-lazy-atom` and `+kerf` from their soft counts at every measure).
* **`keyDK_runLCS2`**: `GXD (keyDK K0)` at the end of every run from `gen0`, so `KeyDefFree` there and
  no register of the result's tree is a key (`keyDefFree_runLCS2`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## The measure -/

/-- **A remembered or present key**: `1` when `K y` or `y` is a key of `cond`. -/
def keyI (K : Nat → Bool) (g : Comp.Gen Map) (y : Nat) : Nat :=
  if (K y || (HoonMap.get g.cond y).isSome) = true then 1 else 0

/-- **The measure of `KeyDefFree`**: the definitions and the keys (present or remembered). -/
def keyDK (K : Nat → Bool) (g : Comp.Gen Map) (y : Nat) : Nat := defD g y + keyI K g y

theorem keyI_le_one (K : Nat → Bool) (g : Comp.Gen Map) (y : Nat) : keyI K g y ≤ 1 := by
  unfold keyI; split <;> omega

/-- **`keyDK` is a family over the remembered keys.** -/
theorem dFam_keyDK : DFam (Map := Map) keyDK where
  snap K g y := by
    unfold keyDK keyI remK
    cases K y <;> cases (HoonMap.get g.cond y).isSome <;> simp
  mono K c g y := by
    unfold keyDK keyI remK
    cases K y <;> cases (HoonMap.get g.cond y).isSome <;> cases (HoonMap.get c y).isSome <;> simp
  keys K c g k v y hk := by
    unfold keyDK keyI remK
    show defD g y + _ ≤ defD g y + _
    dsimp only
    rw [HoonMap.get_put]
    by_cases h : y = k
    · subst h; simp [hk]
    · simp [h]

/-- **The definitions are a floor of `keyDK`** (track C15, C13 7.2): the run at `keyDK` meets the floor `some defD`
(`DLo`), so a family whose `+sect` field is stated at `Sm = true` and that floor sees the definitions there. -/
instance dLo_keyDK : DLo (Map := Map) (some defD) keyDK :=
  ⟨fun f e K g y => by cases e; exact Nat.le_add_right _ _⟩

/-- **`keyDK` at no remembered key is a floor of `keyDK`** (track CU7): the run at `keyDK` from `gen0` meets the floor
`some (keyDK fun _ => false)` (`keyI` is monotone in the remembered keys), so a family whose `+sect` field is stated
at that floor gets the potential over the keys of `cond` at both branch starts (`SectBD`). -/
instance dLo_keyDK0 : DLo (Map := Map) (some (keyDK fun _ => false)) keyDK :=
  ⟨fun f e K g y => by
    cases e
    unfold keyDK keyI
    cases K y <;> cases (HoonMap.get g.cond y).isSome <;> simp⟩

/-- **A step that keeps `cond` counts at `keyDK` from its count at `defD`.** -/
theorem kur_keyOfKC {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop}
    {ro : α → List Nat} {K : Nat → Bool} (h : kurT id (fun _ => True) P ri m Q ro defD) (hc : KC m) :
    kurT id (fun _ => True) P ri m Q ro (keyDK K) := by
  intro g x g' p e
  obtain ⟨l, b, c, q, -⟩ := h g x g' p e
  have hk : ∀ y, keyI K g' y = keyI K g y := fun y => by unfold keyI; rw [hc.keep g x g' e]
  refine ⟨l, b, fun y => ?_, q, fun _ _ => trivial⟩
  have h1 := c y; have h2 := hk y
  simp only [keyDK, id, List.count_nil] at h1 h2 ⊢
  omega

/-! ## The primitives at `keyDK` -/

theorem kc_insertHop (a o1 o2 : Nat) : KC (insertHop a o1 o2 : CM Map Unit) := by
  constructor
  intro g x g' e
  unfold insertHop at e
  split at e
  · cases e; rfl
  · obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
    split at e
    · split at e
      · cases e
      · cases e; rfl
    · cases e

/-- One step of a `rep` of `+sect` puts into `cond` at a key of `made` only. -/
theorem sectStep_keys (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat)
    {g g' : Comp.Gen Map} {acc' : SectAcc Map} (e : sectStep rid yes made acc k g = some (acc', g')) (y : Nat)
    (hy : (HoonMap.get g'.cond y).isSome = true) :
    (HoonMap.get g.cond y).isSome = true ∨ (HoonMap.get made y).isSome = true := by
  unfold sectStep at e
  dsimp only at e
  cases hm : HoonMap.get made k with
  | none => rw [hm] at e; cases e; exact Or.inl hy
  | some p =>
    obtain ⟨df, tag⟩ := p
    rw [hm] at e
    dsimp only at e
    have hk : ∀ v, (HoonMap.get (HoonMap.put g.cond k v) y).isSome = true →
        (HoonMap.get g.cond y).isSome = true ∨ (HoonMap.get made y).isSome = true := fun v h => by
      rw [HoonMap.get_put] at h
      by_cases hyk : y = k
      · subst hyk; right; rw [hm]; rfl
      · rw [if_neg hyk] at h; exact Or.inl h
    split at e
    · cases e; exact Or.inl hy
    · split at e
      · cases e; exact hk _ hy
      · cases e; exact hk _ hy

theorem foldlM_sectStep_keys (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) :
    ∀ (ks : List Nat) (acc : SectAcc Map) {g g' : Comp.Gen Map} {acc' : SectAcc Map},
      (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') → ∀ y,
      (HoonMap.get g'.cond y).isSome = true →
      (HoonMap.get g.cond y).isSome = true ∨ (HoonMap.get made y).isSome = true
  | [], acc, g, g', acc', e, y, hy => by
    simp only [List.foldlM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inl hy
  | k :: ks, acc, g, g', acc', e, y, hy => by
    simp only [List.foldlM] at e
    obtain ⟨a1, g1, e1, e2⟩ := bind_some e
    rcases foldlM_sectStep_keys rid yes made ks a1 e2 y hy with h | h
    · exact sectStep_keys rid yes made acc k e1 y h
    · exact Or.inr h

/-- **Every key after the threading of `+sect` is a key before or a key of `cW`**: it puts at the keys
of `made0 = ~(dif by cond) cW` (keys of `cond`) and of `made1 = ~(dif by cW) cB` (keys of `cW`). -/
theorem sectThread_keys {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)} {g g' : Comp.Gen Map} {u : Unit}
    (e : sectThread rid o0end o1end cB cW g = some (u, g')) (y : Nat) (hy : (HoonMap.get g'.cond y).isSome = true) :
    (HoonMap.get g.cond y).isSome = true ∨ (HoonMap.get cW y).isSome = true := by
  have hd : ∀ (a b : Map (Nat × List Nat)), (HoonMap.get (difM a b) y).isSome = true →
      (HoonMap.get a y).isSome = true := fun a b h => by
    rw [difM, Comp.get_foldl_del] at h
    split at h
    · simp at h
    · exact h
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨acc1, g1, e1, e⟩ := bind_some e
    obtain ⟨acc2, g2, e2, e⟩ := bind_some e
    obtain ⟨u3, g3, e3, e⟩ := bind_some e
    obtain ⟨u4, g4, e4, e5⟩ := bind_some e
    have c3 := (kc_jabBlock _ _).keep _ _ _ e3
    have c4 := (kc_jabBlock _ _).keep _ _ _ e4
    have c5 := (kc_jabBlock _ _).keep _ _ _ e5
    rw [c5, c4, c3] at hy
    rcases foldlM_sectStep_keys rid false _ _ _ e2 y hy with h | h
    · rcases foldlM_sectStep_keys rid true _ _ _ e1 y h with h | h
      · exact Or.inl h
      · exact Or.inl (hd _ _ h)
    · exact Or.inr (hd _ _ h)
  · cases e

/-- **The primitives of `CM` at `keyDK`** (track K1): the steps that keep `cond` from `dAx_defD`;
`+proxy` makes its fresh register a key; the threading of `+sect` puts at keys that are present or
remembered (`sectThread_keys`, `KeysIn`). -/
theorem dAx_keyDK (K : Nat → Bool) : DAx (Map := Map) (keyDK K) where
  same h hb hc := kur_keyOfKC (dAx_defD.same h hb hc) hc
  emir o b ri ro hc := kur_keyOfKC (dAx_defD.emir o b ri ro hc) (KC.emir' o b)
  addOps o A ri ro hc := kur_keyOfKC (dAx_defD.addOps o A ri ro hc) (KC.addOps' o A)
  insertHop a o1 o2 ri := kur_keyOfKC (dAx_defD.insertHop a o1 o2 ri) (kc_insertHop a o1 o2)
  sectThread rid o0end o1end cB cW hK := by
    intro g x g' p e
    obtain ⟨l, b, c, q, -⟩ := dAx_defD.sectThread rid o0end o1end cB cW (keysIn_blind (fun _ _ => rfl) cW) g x g' p e
    refine ⟨l, b, fun y => ?_, q, fun _ _ => trivial⟩
    have hk : keyI K g' y ≤ keyI K g y := by
      unfold keyI
      split
      · rename_i h1
        split
        · exact Nat.le_refl _
        · rename_i h2
          exfalso
          simp only [Bool.or_eq_true] at h1 h2
          rcases h1 with h1 | h1
          · exact h2 (Or.inl h1)
          · rcases sectThread_keys e y h1 with h | h
            · exact h2 (Or.inr h)
            · -- a key of `cW`: remembered, or present at `g` (`KeysIn` at `g`, `y`)
              have := hK g y (0, []) y h
              unfold keyDK keyI at this
              dsimp only at this
              rw [HoonMap.get_put, if_pos rfl] at this
              simp only [Option.isSome_some, Bool.or_true, ↓reduceIte] at this
              have hd : defD { g with cond := HoonMap.put g.cond y ((0 : Nat), ([] : List Nat)) } y = defD g y := rfl
              rw [hd] at this
              split at this
              · rename_i h3; simp only [Bool.or_eq_true] at h3; exact h2 h3
              · omega
      · exact Nat.zero_le _
    have := c y
    simp only [keyDK, id, List.count_nil] at this ⊢
    omega
  proxy r o ri := by
    intro g x g' _ e
    have eb := proxy_blocks r o g x g' e
    unfold Comp.proxy at e
    dsimp only at e
    split at e
    · cases e
      refine ⟨Nat.le_succ _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
      simp only [keyDK, defD, id, List.count_nil]
      have : keyI K { g with re := g.re + 1 } y = keyI K g y := rfl
      omega
    · obtain ⟨tag, -, he⟩ := Option.map_eq_some_iff.mp e
      cases he
      refine ⟨Nat.le_succ _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
      simp only [keyDK, defD, id, List.count_nil]
      have hf : fr g.re (g.re + 1) y = if y = g.re then 1 else 0 := by
        unfold fr; split <;> split <;> omega
      have hk : keyI K { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } y ≤
          keyI K g y + (if y = g.re then 1 else 0) := by
        unfold keyI
        dsimp only
        rw [HoonMap.get_put]
        by_cases hy : y = g.re
        · rw [if_pos hy]; split <;> split <;> omega
        · rw [if_neg hy, if_neg hy]; omega
      rw [hf]
      have := keyI_le_one K g y
      omega

/-! ## The local steps at `keyDK` -/

mutual
theorem kc_walkLazy {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, KC (f o s)) :
    ∀ (o : Nat) (laz : Lazy S), KC (walkLazy f o laz : CM Map Unit)
  | o, mk s fk bd => by
    rw [walkLazy]
    exact KC.bind' (hf o s) fun _ => KC.ite' _ (KC.pure' _)
      (KC.bind' (kc_walkForks hf fk) fun _ => kc_walkBonds hf bd)

theorem kc_walkForks {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, KC (f o s)) :
    ∀ (fk : List (ForkE S)), KC (walkForks f fk : CM Map Unit)
  | [] => by rw [walkForks]; exact KC.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [walkForks]
    exact KC.bind' (kc_walkLazy hf oy y) fun _ => KC.bind' (kc_walkLazy hf on n) fun _ => kc_walkForks hf rest

theorem kc_walkBonds {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, KC (f o s)) :
    ∀ (bd : List (Nat × Lazy S)), KC (walkBonds f bd : CM Map Unit)
  | [] => by rw [walkBonds]; exact KC.pure' _
  | (o, l) :: rest => by
    rw [walkBonds]
    exact KC.bind' (kc_walkLazy hf o l) fun _ => kc_walkBonds hf rest
end

theorem kc_medeL (th : Jmp) (som : Noun) (laz : Lazy S) : KC (medeL th som laz : CM Map Nat) := by
  unfold medeL
  refine KC.bind' (KC.emit' _) fun o => KC.bind' KC.get' fun g => KC.ite' _ (KC.pure' _) ?_
  exact KC.bind' (kc_walkLazy (fun o sur => KC.bind' (kc_sureRequireLook _) fun _ => kc_medeLoop _ _ _) _ _)
    fun _ => KC.pure' _

omit [MapKeys Map] in
/-- **A soft step at the empty soft map counts its `CM` twin** (`SimS`; track K1).  Track C9k: over any pre `P`
and post `Q` read on the `Gen` part and at `le` (only where the `CM` step answers; track CU8: the soft step's pre is
any `P'` that holds at the empty soft map where `P` does, `hp`), as U2's `kurT_ofSimS`
(`Ska/UnaryRunSteps.lean`), which is now this lemma.  Track U4 (U3's generalization of `kurT_ofSimS`): with the
soft invariant `I` / `J`, read at the empty soft map. -/
theorem kur_ofSimS {α : Type} {m : CMS Map α} {n : CM Map α} {le : Bool} {I : GenSf Map → Prop} {P : Comp.Gen Map → Prop}
    {P' : GenSf Map → Prop}
    {ri : List Nat} {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat}
    {J : α → GenSf Map → Prop}
    (h : kurT GenSf.g I P' ri m (fun x s => Q x s.g) ro D (softX (Map := Map) fun _ => []) J)
    (hs : SimS m n le) (hp : ∀ g, P g → P' (GenSf.ofGen g) := by exact fun _ h => h) :
    kurT id (fun g => I (GenSf.ofGen g)) P ri n Q ro D (fun _ => []) (fun x g => J x (GenSf.ofGen g)) := by
  intro g x g' p e
  have e' : m (GenSf.ofGen g) = some (x, GenSf.ofGen g') := by
    cases le
    · rw [hs g, e]; rfl
    · exact hs g (x, g') e
  obtain ⟨l, b, c, q, i⟩ := h _ _ _ (hp g p) e'
  refine ⟨l, b, fun y => ?_, q, fun hi gx => i hi ?_⟩
  · have := c y
    simp only [GenSf.ofGen, softX, List.count_nil, id] at this ⊢
    omega
  · simpa [GenSf.ofGen, softX] using gx

/-- **`+kerf` at every measure** (its soft twin `kurs_kernS` at the empty soft map, `kernS_sim`). -/
theorem kur_kerfD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) :
    kurT id (fun _ => True) (fun _ => True) (sarR nex.laz) (kerf nex : CM Map (Nat × Nat)) (fun _ _ => True)
      (fun _ => []) D := by
  unfold kerf
  refine kur_bind (Dx.emit0 _ rfl (sarR nex.laz)) fun o => ?_
  refine kur_bind (kur_ofSimS (P := fun _ => True) (Q := fun _ _ => True) (kurs_kernS (kuStepsIS_true (S := S) (Map := Map)) Dx (P := fun _ => True) o nex.laz)
    (kernS_sim o nex.laz)) fun r => ?_
  exact kur_pure (fun _ _ => trivial) fun y => by simp

/-- **`+collapse-lazy-atom` at every measure** (its soft twin `kurs_collapseLazyAtomLSD` at the empty
soft map, `collapseLazyAtomLS_lifts`). -/
theorem kur_collapseD {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex : NextL S) :
    kurT id (fun _ => True) (fun _ => True) (sarR nex.laz) (collapseLazyAtomL nex : CM Map (Option (Nat × Nat)))
      (fun _ _ => True) (fun _ => []) D :=
  kur_conseq (kur_ofSimS (le := false) (P := fun _ => True) (Q := fun _ _ => True) (kurs_collapseLazyAtomLSD softPot_nil Dx nex) fun g =>
      collapseLazyAtomLS_lifts HoonMap.empty nex
        (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g)
    (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ y => by simp)

/-- **The local steps at `keyDK`** (track K1): those that keep `cond` from `kuSteps_defD`
(`kur_keyOfKC`), `+past`, `+forl` and done's blocks from `dAx_keyDK`, `+collapse-lazy-atom` and
`+kerf` (they make proxies) from their soft counts at every measure. -/
theorem kuSteps_keyDK (K : Nat → Bool) : KUSteps S Map (keyDK K) where
  split nex := kur_keyOfKC (kuSteps_defD.split nex) (kc_splitL nex)
  into nex axe := kur_keyOfKC (kuSteps_defD.into nex axe) (kc_intoL nex axe)
  copy first second h1 h2 := kur_keyOfKC (kuSteps_defD.copy first second h1 h2) (kc_copyL first second)
  past cod nex nom region := (dAx_keyDK K).past cod nex nom region
  mede th k laz := kur_keyOfKC (kuSteps_defD.mede th k laz) (kc_medeL th k laz)
  collapse nex := kur_collapseD (dAx_keyDK K) nex
  kerf nex := kur_kerfD (dAx_keyDK K) nex
  forl r o := (dAx_keyDK K).forl r o
  doneBlocks := (dAx_keyDK K).doneBlocks

/-! ## `KeyDefFree` at the end of the run -/

theorem gxd_keyDK_gen0 : GXD (keyDK fun _ => false) (gen0 : Comp.Gen Map) [] := fun y => by
  have := gxd_gen0 (Map := Map) y
  have h0 : keyI (fun _ => false) (gen0 : Comp.Gen Map) y = 0 := by
    simp [keyI, gen0, HoonMap.get_empty]
  simp only [keyDK, h0] at this ⊢
  omega

/-- **The potential at most one over `keyDK`** gives `KeyDefFree` and no register of `l` a key. -/
theorem keyDefFree_of_gxd {g : Comp.Gen Map} {l : List Nat} {K : Nat → Bool} (h : GXD (keyDK K) g l) :
    KeyDefFree g.cond g.blocks ∧ ∀ y ∈ l, HoonMap.get g.cond y = Option.none := by
  have nk : ∀ y, keyI K g y = 0 → HoonMap.get g.cond y = Option.none := fun y hk => by
    unfold keyI at hk
    cases e : HoonMap.get g.cond y with
    | none => rfl
    | some v => rw [e] at hk; simp at hk
  refine ⟨fun y hy => nk y ?_, fun y hy => nk y ?_⟩
  · obtain ⟨s, hs⟩ := hy
    obtain ⟨b, hb, hm⟩ := defSite_mem hs
    have := Nat.le_trans (List.count_pos_iff.mpr hm) (sar_count_le_dc hb y)
    have := h y
    simp only [keyDK, defD] at this
    omega
  · have := List.count_pos_iff.mpr hy
    have := h y
    simp only [keyDK] at this
    omega

/-- **`GXD keyDK` at the end of every run of `runLCS2` from `gen0` with the goal `%done`** (track K1):
`kurs_run` over the family `keyDK` (`dFam_keyDK`, `dAx_keyDK`, `kuSteps_keyDK`). -/
theorem keyDK_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    GXD (keyDK fun _ => false) g1.g (sarR nex.laz) := by
  have G := gxd_of_kurT (kurs_run dFam_keyDK dAx_keyDK kuSteps_keyDK (fun K => kuStepsS (dAx_keyDK K))
    (gFam_const _) (KUStepsIS.toG (kuStepsIS_true (S := S) (Map := Map)) kuForkI_true) env snd (fun _ => false) nm
    Option.none [] () [] CGoalL.done [] goalJ_done) trivial h
    (by show GXD (keyDK fun _ => false) gen0 ([] ++ []); exact gxd_keyDK_gen0)
  exact gxd_sub G fun y => by simp [softX]

/-- **`KeyDefFree` at the end of every run** from `gen0`, and no register of the result's tree a key. -/
theorem keyDefFree_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    KeyDefFree g1.g.cond g1.g.blocks ∧ ∀ y ∈ sarR nex.laz, HoonMap.get g1.g.cond y = Option.none :=
  keyDefFree_of_gxd (keyDK_runLCS2 env snd nm h)

/-! ## `+soft-emit` keeps `cond` (for `+soft-done` at `keyDK`) -/

theorem kc_hopOf (o : Nat) (bd : Bool) : KC (hopOf o bd : CM Map (Blob × Jmp)) :=
  ⟨fun g x g' e => by obtain ⟨b, t⟩ := x; rw [(hopOf_eq e).1]⟩

theorem kc_blobAt (o : Nat) : KC (blobAt o : CM Map Blob) := ⟨fun g x g' e => by rw [(blobAt_eq e).1]⟩

theorem kc_softTry (src : Nat) (ned : Need) (pre f nxt : Nat) : KC (softTry src ned pre f nxt : CM Map Nat) := by
  unfold softTry
  exact KC.bind' (KC.emit' _) fun _ => KC.bind' (kc_needOrdAllocRegs _) fun _ => KC.bind' (KC.emit' _) fun _ =>
    KC.bind' KC.re' fun _ => KC.bind' KC.re' fun _ => KC.bind' (KC.emit' _) fun _ => (nrk_monoTryCall _ _ _ _).kc

theorem kc_softFlagLoop (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    KC (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat))
  | [], fla, nxt => by unfold softFlagLoop; exact KC.pure' _
  | (_, r, ned) :: tops, fl :: fla, nxt => by
    unfold softFlagLoop
    exact KC.bind' (kc_softTry _ _ _ _ _) fun n => KC.bind' (kc_softFlagLoop f0 tops fla n) fun _ => KC.pure' _
  | _ :: _, [], _ => by unfold softFlagLoop; exact KC.crash

theorem kc_softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp) (fail : Nat) :
    KC (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold softFlag
  exact KC.bind' KC.re' fun _ => KC.bind' (nrk_reN _).kc fun _ => KC.bind' (kc_softFlagLoop _ _ _ _) fun _ =>
    KC.bind' (KC.emir' _ _) fun _ => KC.bind' (KC.emir' _ _) fun _ => KC.pure' _

theorem kc_softEmitMean (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat) (kon : List Pole)
    (rub : Nat) (hf : ∀ fail, KC (flag fail)) : KC (softEmitMean aux out plain flag kon rub) := by
  unfold softEmitMean
  split
  · exact KC.crash
  · refine KC.bind' KC.re' fun _ => KC.bind' (KC.emit' _) fun _ => KC.bind' (KC.emit' _) fun _ =>
      KC.bind' (kc_blobAt _) fun _ => KC.ite' _ KC.crash ?_
    exact KC.bind' (KC.emir' _ _) fun _ => KC.bind' (hf _) fun _ => KC.bind' (kc_blobAt _) fun _ =>
      KC.ite' _ KC.crash (KC.bind' (KC.emit' _) fun _ => KC.bind' (KC.emit' _) fun _ => KC.emir' _ _)

/-- **`+soft-emit` keeps `cond`** (track K1): it writes blocks only. -/
theorem kc_softEmit (o : Nat) (s : SoftCall) : KC (softEmit (Map := Map) o s : CM Map Unit) := by
  unfold softEmit
  refine KC.ite' _ (KC.pure' _) (KC.bind' (nrk_softCutsM _ _ _ _ _).kc fun _ => ?_)
  refine KC.bind' (kc_hopOf _ _) fun _ => KC.ite' _ (KC.emir' _ _) ?_
  refine KC.bind' (kc_hopOf _ _) fun _ => KC.bind' (nrk_softConsM _ _ _ _).kc fun _ => ?_
  refine KC.ite' _ (kc_softEmitMean _ _ _ _ _ _ fun _ => kc_softFlag _ _ _ _ _ _) ?_
  refine KC.bind' (KC.ite' _ (KC.emit' _) (KC.ite' _ (KC.bind' KC.re' fun _ => KC.bind' KC.re' fun _ =>
    KC.bind' KC.re' fun _ => KC.bind' (KC.emit' _) fun _ => KC.bind' (KC.emir' _ _) fun _ => KC.emit' _) KC.crash))
    fun _ => KC.bind' (KC.emit' _) fun _ => KC.bind' KC.get' fun _ => ?_
  split
  · exact KC.crash
  · exact KC.bind' (kc_softFlag _ _ _ _ _ _) fun _ => KC.pure' _
  · exact KC.bind' (NRK.foldlM' (fun _ _ => nrk_monoTryCall _ _ _ _) _ _).kc fun _ =>
      KC.bind' (KC.emir' _ _) fun _ => KC.emir' _ _

#check @keyI
#check @keyDK
#check @dFam_keyDK
#check @dLo_keyDK
#check @dLo_keyDK0
#print axioms dLo_keyDK
#check @kur_keyOfKC
#check @sectThread_keys
#check @dAx_keyDK
#check @kur_ofSimS
#check @kuSteps_keyDK
#check @keyDefFree_of_gxd
#check @keyDK_runLCS2
#check @keyDefFree_runLCS2
#print axioms keyDefFree_runLCS2
#check @kc_softEmit

end Raw
end SkaModel
end Formalization
