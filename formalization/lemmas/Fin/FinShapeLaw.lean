import lemmas.Fin.FinShapeHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # L1, (SHAPE-SURE): the sure need of `+run-shape` is right (track FIN, run ten, 2026-12-21)

`+run-shape` (`runShape` of `lemmas/Run/Model/Ska/RunShape.lean`) gives a `laze`; `l.sure` is the need that is
SURE: asked on every path through the nomm, before anything that can be observed.  The law, by induction on the
nomm, with the goal the walk gives each part:

    runShape env sup nm goal st = some (l, st') →
    ∀ x, Ann env.cod nm x → SupAt env.cod sup x → ¬ HasS l.sure x → ∀ t m r,
      nommF libT (A 0) env.cod m t x nm = some r → r = Tone.two t ∨ ∃ v, r = Tone.zero v ∧ GoalLacks goal v

In words: on a subject that does not have what the sure need asks (`HasS` of `FinShapeSem.lean`: a cell of the
shape or an axis of a look is missing), the nomm, whenever its run ends, crashes with the trace it was ENTERED
with, or returns a product that does not have what the sure need of its goal asks.  At the goals `%done` and
`%pick` the second case is empty.

What the law takes of the environment (`ShEnv env`): `CodeOK` of `env.cod`; a flag `pure` at `&` is right
(`PureBell`, for (HINTED-LAW) and the calls); the sure need that a direct call reads (`[%none ~]` at a jet, else
`env.sure`) satisfies (SURE-READ); a need of a callee holds no `%lax`.  `+sound-far` is right with no premise
(`soundFar_sound`, `FinEnvC.lean`).

`SupAt env.cod sup x`: where `sup` is `[~ s]`, the subject is a product of `s` (the walk sets `sup` to `p` under
`[%7 p q]`; `+made` reads it at a direct call whose subject formula is `[%0 1]`).

Where the trace matters: a sure need rides over a part that is evaluated BEFORE the part that asks it only when
`+laze-past` lets it (`Past`): the part is not `+hinted`, so by (HINTED-LAW) it ends in a product or in a crash
with the entry trace.  A hint that pushes onto the trace (`$hint-dynamic`, `%mean`) and a static hint of
`$hint-static` give the bunt sure need for their body (`+laze-bound`), so nothing is claimed across them. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

variable {S : Type} [HoonSet S]

/-! ## 1. The statement -/

/-- What the law takes of the environment of `+run-shape`. -/
structure ShEnv (env : ShapeEnv) (gul : Noun := A 0) : Prop where
  hc : CodeOK libT env.cod
  pure : ∀ b, env.pure b = some true → PureBell (gul := gul) env.cod b
  sure : ∀ b, SureReadAt (gul := gul) env.cod b (if env.jet b then NeedOrd.none else env.sure b)
  nolax : ∀ b nd, env.need b = some nd → ordNoLax nd = true

/-- The subject is a product of `sup`, where there is one. -/
def SupAt (code : Bell → Option Nomm) (sup : Option Nomm) (x : Noun) (gul : Noun := A 0) : Prop :=
  ∀ s, sup = some s → ∃ x0 m t, nommF libT gul code m t x0 s = some (Tone.zero x)

/-- A product does not have what the sure need of the goal asks. -/
def GoalLacks : GoalS S → Noun → Prop
  | GoalS.next laz, v => ¬ HasS laz.sure v
  | GoalS.done, _ => False
  | GoalS.pick, _ => False

/-- A run of the nomm on `x` with the trace `t`, when it ends, crashes with `t` or gives a product with `lack`. -/
def PLaw (code : Bell → Option Nomm) (t : Trace) (x : Noun) (nm : Nomm) (lack : Noun → Prop) (gul : Noun := A 0) : Prop :=
  ∀ m r, nommF libT gul code m t x nm = some r → r = Tone.two t ∨ ∃ v, r = Tone.zero v ∧ lack v

/-- **The sure law of one result**: on a subject that does not have what `s` asks. -/
def SureLaw (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (lack : Noun → Prop) (s : SureO S) (gul : Noun := A 0) :
    Prop :=
  ∀ x, Ann code nm x → SupAt (gul := gul) code sup x → ¬ HasS s x → ∀ t, PLaw (gul := gul) code t x nm lack

theorem SureLaw.mono {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm} {lack lack' : Noun → Prop}
    {s : SureO S} (h : SureLaw (gul := gul) code sup nm lack s) (hl : ∀ v, lack v → lack' v) :
    SureLaw (gul := gul) code sup nm lack' s := fun x ha hs hx t m r hr =>
  (h x ha hs hx t m r hr).imp id (fun ⟨v, e, l⟩ => ⟨v, e, hl v l⟩)

/-- A sure need that asks nothing claims nothing. -/
theorem sureLaw_bunt {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm} {lack : Noun → Prop}
    {s : SureO S} (h : s = SureO.bunt) : SureLaw (gul := gul) code sup nm lack s := fun x _ _ hx => by
  rw [h] at hx; exact absurd (hasS_bunt x) hx

theorem lacks_none {v : Noun} : ¬ GoalLacks (GoalS.next (noneL : Laze S)) v := fun h => h (hasS_bunt v)

theorem lacks_this {v : Noun} : ¬ GoalLacks (GoalS.next (thisL : Laze S)) v := fun h => h (hasS_ned (hasO_this v))

theorem hasS_simple_this (v : Noun) : HasS (thisL : Laze S).sure v := hasS_ned (hasO_this v)

/-- A product lacks the goal exactly when it lacks the sure need of `simple`. -/
theorem lacks_simple {goal : GoalS S} {v : Noun} (h : ¬ HasS (simpleS goal).sure v) : GoalLacks goal v := by
  cases goal with
  | next l => exact h
  | done => exact h (hasS_simple_this v)
  | pick => exact h (hasS_simple_this v)

/-! ## 2. `+laze-past` and `+laze-copy` on the sure need -/

/-- What `+laze-past` leaves of a sure need: nothing, or the need as it was, and then it asks nothing or the
nomm is not hinted. -/
def Past (env : ShapeEnv) (nom : Nomm) (l l' : Laze S) : Prop :=
  l'.sure = SureO.bunt ∨ (l' = l ∧ (sureEmptyO l.sure = true ∨ hinted env.pure nom = some false))

theorem past_lacks {env : ShapeEnv} {nom : Nomm} {l l' : Laze S} {x : Noun} (h : Past env nom l l')
    (hx : ¬ HasS l'.sure x) : ¬ HasS l.sure x ∧ hinted env.pure nom = some false := by
  rcases h with h | ⟨rfl, h | h⟩
  · rw [h] at hx; exact absurd (hasS_bunt x) hx
  · exact absurd (hasS_empty h x) hx
  · exact ⟨hx, h⟩

/-- The sure need of `+laze-copy`. -/
def Copy (l1 l2 l : Laze S) : Prop :=
  l.sure = ⟨uniOrd l1.sure.ned l2.sure.ned, HoonSet.uni l1.sure.lok l2.sure.lok⟩

theorem copy_lacks {l1 l2 l : Laze S} {x : Noun} (h : Copy l1 l2 l) (hx : ¬ HasS l.sure x) (h1 : HasS l1.sure x) :
    ¬ HasS l2.sure x := fun h2 => hx (by rw [h]; exact hasS_uni h1 h2)

theorem copy_bunt_lacks {l1 l2 l : Laze S} {x : Noun} (h : Copy l1 l2 l) (h2 : l2.sure = SureO.bunt)
    (hx : ¬ HasS l.sure x) : ¬ HasS l1.sure x := fun h1 =>
  copy_lacks h hx h1 (by rw [h2]; exact hasS_bunt x)

/-! ## 3. The runs of the parts -/

theorem tb_first {o : Option Tone} {k : Noun → Option Tone} {r : Tone} {t : Trace} {L : Noun → Prop}
    (h : tbind o k = some r) (ho : ∀ w, o = some w → w = Tone.two t ∨ ∃ v, w = Tone.zero v ∧ L v) :
    r = Tone.two t ∨ ∃ a, L a ∧ o = some (Tone.zero a) ∧ k a = some r := by
  cases o with
  | none => simp [tbind] at h
  | some w =>
    rcases ho w rfl with rfl | ⟨v, rfl, hl⟩
    · have h' : some (Tone.two t) = some r := h
      cases h'
      exact Or.inl rfl
    · exact Or.inr ⟨v, hl, rfl, h⟩

/-- (HINTED-LAW) as a `PLaw`. -/
theorem clean_of_hinted {env : ShapeEnv} (H : ShEnv (gul := gul) env) {nm : Nomm} (h : hinted env.pure nm = some false)
    {x : Noun} (ha : Ann env.cod nm x) (t : Trace) : PLaw (gul := gul) env.cod t x nm (fun _ => True) := fun m r hr =>
  (hinted_law (gul := gul) H.hc H.pure nm h x ha m t r hr).imp id (fun ⟨v, e⟩ => ⟨v, e, trivial⟩)

/-- Two parts in a row, neither of which can return with a lack: the whole crashes at once. -/
theorem bin_two {code : Bell → Option Nomm} {t : Trace} {x : Noun} {n : Nat} {a b : Nomm}
    {K : Noun → Noun → Option Tone} {r : Tone}
    (hr : tbind (nommF libT gul code n t x a) (fun u => tbind (nommF libT gul code n t x b) (fun w => K u w))
      = some r)
    (h : PLaw (gul := gul) code t x a (fun _ => False) ∨
      (PLaw (gul := gul) code t x a (fun _ => True) ∧ PLaw (gul := gul) code t x b (fun _ => False))) : r = Tone.two t := by
  rcases h with hA | ⟨hA, hB⟩
  · rcases tb_first hr (hA n) with rfl | ⟨_, la, -, -⟩
    · rfl
    · exact la.elim
  · rcases tb_first hr (hA n) with rfl | ⟨_, -, -, hr⟩
    · rfl
    rcases tb_first hr (hB n) with rfl | ⟨_, lb, -, -⟩
    · rfl
    · exact lb.elim

/-- The two cases of a node whose parts `a` then `b` are run for goals that cannot be lacked, the need of `b`
past `a`. -/
theorem bin_split {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {a b : Nomm} {l1 l2 l2' l : Laze S}
    {x : Noun} (t : Trace) (hl : Copy l1 l2' l) (hp : Past env a l2 l2')
    (h1 : SureLaw (gul := gul) env.cod sup a (fun _ => False) l1.sure) (h2 : SureLaw (gul := gul) env.cod sup b (fun _ => False) l2.sure)
    (haA : Ann env.cod a x) (haB : Ann env.cod b x) (hs : SupAt (gul := gul) env.cod sup x) (hx : ¬ HasS l.sure x) :
    PLaw (gul := gul) env.cod t x a (fun _ => False) ∨
      (PLaw (gul := gul) env.cod t x a (fun _ => True) ∧ PLaw (gul := gul) env.cod t x b (fun _ => False)) := by
  by_cases hA : HasS l1.sure x
  · obtain ⟨hx2, hh⟩ := past_lacks hp (copy_lacks hl hx hA)
    exact Or.inr ⟨clean_of_hinted H hh haA t, h2 x haB hs hx2 t⟩
  · exact Or.inl (h1 x haA hs hA t)

/-! ## 4. The law at each node, from the laws of its parts -/

/-- `[p q]` under `%pick`. -/
theorem cons_pick_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLaw (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLaw (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLaw (gul := gul) env.cod sup (Nomm.cons p q) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq⟩ := ha.cons
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    exact Or.inl (bin_two hr (bin_split H t hl hp h1 h2 hap haq hs hx))

/-- `[%5 p q]`. -/
theorem five_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLaw (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLaw (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLaw (gul := gul) env.cod sup (Nomm.n5 p q) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq⟩ := ha.five
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    exact Or.inl (bin_two hr (bin_split H t hl hp h1 h2 hap haq hs hx))

/-- `[%12 p q]`. -/
theorem twelve_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLaw (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLaw (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLaw (gul := gul) env.cod sup (Nomm.n12 p q) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq⟩ := ha.twelve
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    exact Or.inl (bin_two hr (bin_split H t hl hp h1 h2 hap haq hs hx))

/-- The indirect call `[%2 p q ~]`. -/
theorem two_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLaw (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLaw (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLaw (gul := gul) env.cod sup (Nomm.n2 p q none) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq⟩ := ha.two
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    exact Or.inl (bin_two hr (bin_split H t hl hp h1 h2 hap haq hs hx))

/-- `[p q]` under `[%next laz]`: the halves of `+laze-split`. -/
theorem consNext_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm}
    {laz hed tel hed' l1 l2 l2' l : Laze S} (hsp : lazeSplit laz = some (hed, tel)) (hph : Past env q hed hed')
    (h2 : SureLaw (gul := gul) env.cod sup q (fun v => ¬ HasS tel.sure v) l2.sure) (hp2 : Past env p l2 l2')
    (h1 : SureLaw (gul := gul) env.cod sup p (fun v => ¬ HasS hed'.sure v) l1.sure) (hl : Copy l1 l2' l) :
    SureLaw (gul := gul) env.cod sup (Nomm.cons p q) (fun v => ¬ HasS laz.sure v) l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq⟩ := ha.cons
  have hsplit := lazeSplit_sure hsp
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    by_cases hA : HasS l1.sure x
    · obtain ⟨hx2, hh⟩ := past_lacks hp2 (copy_lacks hl hx hA)
      rcases tb_first hr (clean_of_hinted H hh hap t n) with rfl | ⟨a, -, -, hr⟩
      · exact Or.inl rfl
      rcases tb_first hr (h2 x haq hs hx2 t n) with rfl | ⟨b, lb, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl, fun hh => lb (lazeSplitSure_has hsplit hh).2⟩
    · rcases tb_first hr (h1 x hap hs hA t n) with rfl | ⟨a, la, -, hr⟩
      · exact Or.inl rfl
      obtain ⟨la', hh⟩ := past_lacks hph la
      rcases tb_first hr (clean_of_hinted H hh haq t n) with rfl | ⟨b, -, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl, fun hh => la' (lazeSplitSure_has hsplit hh).1⟩

/-- `[%0 1]`. -/
theorem zero_one_law {code : Bell → Option Nomm} {sup : Option Nomm} {g : Laze S} :
    SureLaw (gul := gul) code sup (Nomm.n0 1) (fun v => ¬ HasS g.sure v) g.sure := by
  intro x _ _ hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep, slot?_one] at hr
    cases hr
    exact Or.inr ⟨_, rfl, hx⟩

/-- `[%0 ax]`: `+laze-from`. -/
theorem zero_law {code : Bell → Option Nomm} {sup : Option Nomm} {ax : Nat} {g l : Laze S}
    (hf : lazeFrom ax g = some l) : SureLaw (gul := gul) code sup (Nomm.n0 ax) (fun v => ¬ HasS g.sure v) l.sure := by
  intro x _ _ hx t m r hr
  have hfs := lazeFrom_sure hf
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    cases hsl : slot? ax x with
    | none => rw [hsl] at hr; cases hr; exact Or.inl rfl
    | some v =>
      rw [hsl] at hr
      cases hr
      exact Or.inr ⟨_, rfl, fun hh => hx (fromSureS_has hfs hsl hh)⟩

/-- `[%3 p]`. -/
theorem three_law {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {lack : Noun → Prop} {s : SureO S}
    (h : SureLaw (gul := gul) code sup p (fun _ => False) s) : SureLaw (gul := gul) code sup (Nomm.n3 p) lack s := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (h x ha.three hs hx t n) with rfl | ⟨_, la, -, -⟩
    · exact Or.inl rfl
    · exact la.elim

/-- `[%4 p]`. -/
theorem four_law {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {lack : Noun → Prop} {s : SureO S}
    (h : SureLaw (gul := gul) code sup p (fun _ => False) s) : SureLaw (gul := gul) code sup (Nomm.n4 p) lack s := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (h x ha.four hs hx t n) with rfl | ⟨_, la, -, -⟩
    · exact Or.inl rfl
    · exact la.elim

/-- `[%6 p q r]`: the sure need is that of the test under `%pick`. -/
theorem six_law {code : Bell → Option Nomm} {sup : Option Nomm} {p q r' : Nomm} {lack : Noun → Prop}
    {lc lz l : Laze S} (h : SureLaw (gul := gul) code sup p (fun _ => False) lc.sure) (hl : Copy lc lz l)
    (hz : lz.sure = SureO.bunt) : SureLaw (gul := gul) code sup (Nomm.n6 p q r') lack l.sure := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (h x ha.six.1 hs (copy_bunt_lacks hl hz hx) t n) with rfl | ⟨_, la, -, -⟩
    · exact Or.inl rfl
    · exact la.elim

/-- `[%7 p q]`. -/
theorem seven_law {code : Bell → Option Nomm} (hc : CodeOK libT code) {sup : Option Nomm} {p q : Nomm}
    {lack : Noun → Prop} {lq l : Laze S} (hq : SureLaw (gul := gul) code (some p) q lack lq.sure)
    (hp : SureLaw (gul := gul) code sup p (fun v => ¬ HasS lq.sure v) l.sure) : SureLaw (gul := gul) code sup (Nomm.n7 p q) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq⟩ := ha.seven hc
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (hp x hap hs hx t n) with rfl | ⟨a, la, hpa, hr⟩
    · exact Or.inl rfl
    exact hq a (haq n t a hpa) (fun s e => by cases e; exact ⟨x, n, t, hpa⟩) la t n r hr

/-- `[%10 [a v] q]`: `+laze-into`. -/
theorem ten_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {a : Nat} {v q : Nomm}
    {g don rec rec' lDon lDon' lRec l : Laze S} (hin : lazeInto a g = some (don, rec))
    (hpr : Past env v rec rec') (hd : SureLaw (gul := gul) env.cod sup v (fun u => ¬ HasS don.sure u) lDon.sure)
    (hpd : Past env q lDon lDon') (hrc : SureLaw (gul := gul) env.cod sup q (fun u => ¬ HasS rec'.sure u) lRec.sure)
    (hl : Copy lRec lDon' l) : SureLaw (gul := gul) env.cod sup (Nomm.n10 a v q) (fun u => ¬ HasS g.sure u) l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hav, haq⟩ := ha.ten
  have hinto := lazeInto_sure hin
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    split at hr
    · cases hr; exact Or.inl rfl
    by_cases hR : HasS lRec.sure x
    · obtain ⟨hxd, hh⟩ := past_lacks hpd (copy_lacks hl hx hR)
      rcases tb_first hr (clean_of_hinted H hh haq t n) with rfl | ⟨tq, -, -, hr⟩
      · exact Or.inl rfl
      rcases tb_first hr (hd x hav hs hxd t n) with rfl | ⟨xv, lv, -, hr⟩
      · exact Or.inl rfl
      cases he : edit? a xv tq with
      | none => rw [he] at hr; cases hr; exact Or.inl rfl
      | some e =>
        rw [he] at hr
        cases hr
        exact Or.inr ⟨_, rfl, fun hh => lv (lazeIntoSure_has hinto he hh).1⟩
    · rcases tb_first hr (hrc x haq hs hR t n) with rfl | ⟨tq, lt, -, hr⟩
      · exact Or.inl rfl
      obtain ⟨lt', hh⟩ := past_lacks hpr lt
      rcases tb_first hr (clean_of_hinted H hh hav t n) with rfl | ⟨xv, -, -, hr⟩
      · exact Or.inl rfl
      cases he : edit? a xv tq with
      | none => rw [he] at hr; cases hr; exact Or.inl rfl
      | some e =>
        rw [he] at hr
        cases hr
        exact Or.inr ⟨_, rfl, fun hh => lt' (lazeIntoSure_has hinto he hh).2⟩

/-- A static hint that is not of `$hint-static`: the law of its body. -/
theorem hintS_law {code : Bell → Option Nomm} {sup : Option Nomm} {tag : Nat} {q : Nomm} {body : Noun}
    {lack : Noun → Prop} {s : SureO S} (h : SureLaw (gul := gul) code sup q lack s) :
    SureLaw (gul := gul) code sup (Nomm.n11s tag q body) lack s := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (h x ha.hintS hs hx t n) with rfl | ⟨a, la, -, hr⟩
    · exact Or.inl rfl
    cases hr
    exact Or.inr ⟨_, rfl, la⟩

/-- A dynamic hint that is not of `$hint-dynamic`, with a safe hint formula: the law of its body. -/
theorem hintD_safe_law {code : Bell → Option Nomm} {sup : Option Nomm} {tag : Nat} {h q : Nomm} {body : Noun}
    {lack : Noun → Prop} {s : SureO S} (hd : hintDynamic tag = false) (hsafe : safeNomm h = true)
    (hq : SureLaw (gul := gul) code sup q lack s) : SureLaw (gul := gul) code sup (Nomm.n11d tag h q body) lack s := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep, stopTag_dynamic hd, Bool.false_eq_true, if_false] at hr
    rcases tb_first (t := t) (L := fun _ => True) hr (fun w hw => Or.inr
      ((safeNomm_zero h hsafe n t x w hw).imp fun v e => ⟨e, trivial⟩)) with rfl | ⟨c, -, -, hr⟩
    · exact Or.inl rfl
    rcases tb_first hr (hq x ha.hintD.2 hs hx t n) with rfl | ⟨a, la, -, hr⟩
    · exact Or.inl rfl
    cases hr
    exact Or.inr ⟨_, rfl, la⟩

/-- A dynamic hint that is not of `$hint-dynamic`: the need of the body past the hint formula. -/
theorem hintD_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {tag : Nat} {h q : Nomm} {body : Noun}
    {lack : Noun → Prop} {lf lf' lt l : Laze S} (hd : hintDynamic tag = false)
    (hq : SureLaw (gul := gul) env.cod sup q lack lf.sure) (hp : Past env h lf lf')
    (ht : SureLaw (gul := gul) env.cod sup h (fun _ => False) lt.sure) (hl : Copy lt lf' l) :
    SureLaw (gul := gul) env.cod sup (Nomm.n11d tag h q body) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hah, haq⟩ := ha.hintD
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep, stopTag_dynamic hd, Bool.false_eq_true, if_false] at hr
    by_cases hT : HasS lt.sure x
    · obtain ⟨hxf, hh⟩ := past_lacks hp (copy_lacks hl hx hT)
      rcases tb_first hr (clean_of_hinted H hh hah t n) with rfl | ⟨c, -, -, hr⟩
      · exact Or.inl rfl
      rcases tb_first hr (hq x haq hs hxf t n) with rfl | ⟨a, la, -, hr⟩
      · exact Or.inl rfl
      cases hr
      exact Or.inr ⟨_, rfl, la⟩
    · rcases tb_first hr (ht x hah hs hT t n) with rfl | ⟨_, la, -, -⟩
      · exact Or.inl rfl
      · exact la.elim

/-- A dynamic hint of `$hint-dynamic`: the sure need is that of the hint formula. -/
theorem hintDyn_law {code : Bell → Option Nomm} {sup : Option Nomm} {tag : Nat} {h q : Nomm} {body : Noun}
    {lack : Noun → Prop} {lt lz l : Laze S} (ht : SureLaw (gul := gul) code sup h (fun _ => False) lt.sure)
    (hl : Copy lt lz l) (hz : lz.sure = SureO.bunt) : SureLaw (gul := gul) code sup (Nomm.n11d tag h q body) lack l.sure := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (ht x ha.hintD.1 hs (copy_bunt_lacks hl hz hx) t n) with rfl | ⟨_, la, -, -⟩
    · exact Or.inl rfl
    · exact la.elim

/-- `%mean`: the sure need is that of the formula of the trap; its goal is the need of the bell where `+sound`
holds, and then no product lacks it. -/
theorem mean_law {code : Bell → Option Nomm} {sup : Option Nomm} {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {lack : Noun → Prop} {la lt lz l : Laze S}
    (hla : la.sure = SureO.bunt ∨
      ∃ ned, la.sure = ⟨ned, HoonSet.empty⟩ ∧ soundFar code 3 p ned = some true ∧ ordNoLax ned = true)
    (ht : SureLaw (gul := gul) code sup p (fun v => ¬ HasS la.sure v) lt.sure) (hl : Copy lt lz l)
    (hz : lz.sure = SureO.bunt) : SureLaw (gul := gul) code sup (Nomm.mean p b q body k) lack l.sure := by
  intro x ha hs hx t m r hr
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    rcases tb_first hr (ht x ha.mean.1 hs (copy_bunt_lacks hl hz hx) t n) with rfl | ⟨a, la', hpa, -⟩
    · exact Or.inl rfl
    · exfalso
      rcases hla with e | ⟨ned, e, hsd, hnl⟩
      · rw [e] at la'; exact la' (hasS_bunt a)
      · rw [e] at la'
        exact la' (hasS_ned (hasO_of_parts ned a hnl (soundFar_sound code 3 p ned hsd n t x a hpa)))

/-- A product of the subject formula of a call is a product of what `+made` gives. -/
theorem made_prod {code : Bell → Option Nomm} {p : Nomm} {sup : Option Nomm} {x a : Noun} {n : Nat} {t : Trace}
    (hpa : nommF libT gul code n t x p = some (Tone.zero a)) (hs : SupAt (gul := gul) code sup x) :
    ∃ x0 m t', nommF libT gul code m t' x0 (made p sup) = some (Tone.zero a) := by
  unfold made
  split
  · rename_i s
    cases n with
    | zero => cases hpa
    | succ n =>
      rw [nommF_succ] at hpa
      simp only [nommStep, slot?_one, Option.some.injEq, Tone.zero.injEq] at hpa
      subst hpa
      exact hs s rfl
  · exact ⟨x, n, t, hpa⟩

/-- **The direct call**: where the need of the callee is the goal of the subject formula (the call is not
soft), a subject that lacks it crashes the callee at once: `+sound` excludes the lack, or `+need-soft` is `|`
and neither part is hinted, and then (SURE-READ) of the callee's sure need applies. -/
theorem call_law {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {b : Bell} {k : Option Noun}
    {lack : Noun → Prop} {lf0 lf ls l : Laze S}
    (h0 : SureLaw (gul := gul) env.cod sup q (fun _ => False) lf0.sure) (hpf : Past env p lf0 lf)
    (hls : SureLaw (gul := gul) env.cod sup p (fun v => ∃ ned, ¬ hasO ned v ∧ ordNoLax ned = true ∧
      softTest env p q b k ned (if env.jet b then NeedOrd.none else env.sure b) sup = some false) ls.sure)
    (hl : Copy ls lf l) : SureLaw (gul := gul) env.cod sup (Nomm.n2 p q (some (b, k))) lack l.sure := by
  intro x ha hs hx t m r hr
  obtain ⟨hap, haq, nb, hnb, hfit⟩ := ha.direct H.hc
  cases m with
  | zero => cases hr
  | succ n =>
    rw [nommF_succ] at hr
    simp only [nommStep] at hr
    by_cases hA : HasS ls.sure x
    · obtain ⟨hx0, hh⟩ := past_lacks hpf (copy_lacks hl hx hA)
      rcases tb_first hr (clean_of_hinted H hh hap t n) with rfl | ⟨a, -, -, hr⟩
      · exact Or.inl rfl
      rcases tb_first hr (h0 x haq hs hx0 t n) with rfl | ⟨_, lb, -, -⟩
      · exact Or.inl rfl
      · exact lb.elim
    · rcases tb_first hr (hls x hap hs hA t n) with rfl | ⟨a, ⟨ned, hna, hnl, hst⟩, hpa, hr⟩
      · exact Or.inl rfl
      unfold softTest at hst
      cases hsd : soundS env (made p sup) ned with
      | none => rw [hsd] at hst; cases hst
      | some sd =>
        rw [hsd] at hst
        simp only [Option.bind_some] at hst
        cases sd with
        | true =>
          exfalso
          obtain ⟨x0, m', t', hm⟩ := made_prod (gul := gul) hpa hs
          exact hna (hasO_of_parts ned a hnl (soundFar_sound env.cod 3 _ ned hsd m' t' x0 a hm))
        | false =>
          simp only [Bool.false_eq_true, if_false] at hst
          obtain ⟨hns, hpq⟩ := orB_false hst
          obtain ⟨-, hhq⟩ := orB_false hpq
          rcases tb_first hr (clean_of_hinted H hhq haq t n) with rfl | ⟨g, -, -, hr⟩
          · exact Or.inl rfl
          rw [hnb] at hr
          have hr' : nommF libT gul env.cod n t a nb = some r := hr
          have hparts : hasPartsOrd ned a = false := by
            cases hpp : hasPartsOrd ned a with
            | false => rfl
            | true => exact absurd (hasO_of_parts ned a hnl hpp) hna
          exact Or.inl (sureAt_of_sureReadAt (H.sure b) hns nb hnb a (hfit n t a hpa) hparts n t r hr')

end Drv
end Formalization.SkaModel.RunSpec
